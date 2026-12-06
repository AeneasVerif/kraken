/*
 * C99 baseline implementation of `lrat_check_bytes` matching `LratBytesProg.lean`
 * algorithm, workspace layout, and bounds checks 1-for-1.
 */
#include <stdint.h>
#include <string.h>

static inline int lb_is_ws(uint64_t b) {
  return b == 32ULL || (b - 9ULL) < 5ULL;
}

static inline const uint8_t *lb_skip_ws_comments(const uint8_t *p, const uint8_t *cend) {
  while (p != cend) {
    uint64_t b = *p;
    if (lb_is_ws(b)) {
      p++;
    } else if (b == 99ULL) {
      p++;
      while (p != cend) {
        uint8_t c = *p++;
        if (c == 10u) break;
      }
    } else {
      break;
    }
  }
  return p;
}

static inline int lb_skip_ws1(const uint8_t **out, const uint8_t *cur, const uint8_t *cend) {
  if (cur == cend || !lb_is_ws(*cur)) return 0;
  cur++;
  while (cur != cend && lb_is_ws(*cur)) cur++;
  *out = cur;
  return 1;
}

static inline int lb_read_dimacs_nat(
    uint64_t *val_out, const uint8_t **cur_out, const uint8_t *cur, const uint8_t *cend) {
  if (cur == cend) return 0;
  uint64_t d0 = (uint64_t)(*cur) - 48ULL;
  if (d0 >= 10ULL) return 0;
  const uint8_t *p = cur + 1;
  uint64_t acc = d0;
  while (p != cend) {
    uint64_t b = *p;
    uint64_t d = b - 48ULL;
    if (d < 10ULL) {
      acc = acc * 10ULL + d;
      if (acc >= 268435456ULL) return 0;
      p++;
    } else if (lb_is_ws(b)) {
      break;
    } else {
      return 0;
    }
  }
  *val_out = acc;
  *cur_out = p;
  return 1;
}

static inline int lb_read_leb128(
    uint64_t *u_out, const uint8_t **cur_out, const uint8_t *p, const uint8_t *pend) {
  uint64_t acc = 0ULL;
  uint64_t sh = 0ULL;
  for (;;) {
    if (p == pend) return 0;
    uint64_t b = *p++;
    acc |= (b & 127ULL) << sh;
    if ((b & 128ULL) != 0ULL) {
      sh += 7ULL;
      if (sh >= 28ULL) return 0;
    } else {
      *u_out = acc;
      *cur_out = p;
      return 1;
    }
  }
}

static inline uint64_t lb_rd64(const uint8_t *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}

static inline void lb_wr64(uint8_t *p, uint64_t v) {
  memcpy(p, &v, 8);
}

static inline int32_t lb_rd32s(const uint8_t *p) {
  int32_t v;
  memcpy(&v, p, 4);
  return v;
}

static inline void lb_wr32s(uint8_t *p, int32_t v) {
  memcpy(p, &v, 4);
}

static inline void lb_assigned_lit(
    const int8_t *vb, int64_t lit, uint64_t *idx_out, int64_t *val_out) {
  uint64_t u = (uint64_t)lit;
  uint64_t s = (lit < 0) ? ~0ULL : 0ULL;
  uint64_t idx = (u ^ s) - s;
  uint64_t b = (uint64_t)(int64_t)vb[idx];
  *idx_out = idx;
  *val_out = (int64_t)((b ^ s) - s);
}

static inline int lb_assign_lit_checked(
    int8_t *vb, uint8_t *tlim, uint8_t **te, int64_t lit, uint64_t idx) {
  if (*te == tlim) return 0;
  uint64_t s = (lit < 0) ? ~0ULL : 0ULL;
  vb[idx] = (int8_t)(uint8_t)(s | 1ULL);
  lb_wr32s(*te, (int32_t)lit);
  *te += 4;
  return 1;
}

static inline void lb_backtrack(int8_t *vb, uint8_t *tb, uint8_t *te) {
  for (uint8_t *t = tb; t != te; t += 4) {
    int64_t tlit = (int64_t)lb_rd32s(t);
    uint64_t s = (tlit < 0) ? ~0ULL : 0ULL;
    uint64_t idx = (((uint64_t)tlit) ^ s) - s;
    vb[idx] = 0;
  }
}

static inline int lb_rup_inner(
    int8_t *vb, uint8_t *tlim, const uint8_t *als, uint8_t **te_io, int64_t *unit_out) {
  const uint8_t *l = als;
  int64_t unit = 0;
  uint8_t *te = *te_io;
  for (;;) {
    int32_t lit32 = lb_rd32s(l);
    if (lit32 == 0) {
      *te_io = te;
      *unit_out = unit;
      return 1;
    }
    int64_t lit = (int64_t)lit32;
    uint64_t idx;
    int64_t val;
    lb_assigned_lit(vb, lit, &idx, &val);
    l += 4;
    if (val < 0) {
      if (unit == -lit) return 0;
    } else {
      if (unit != 0 && unit != lit) return 0;
      if (val == 0) {
        if (!lb_assign_lit_checked(vb, tlim, &te, lit, idx)) return 0;
      }
      unit = lit;
    }
  }
}

uint64_t lb_parse_dimacs_header(const uint8_t *cnf_ptr, const uint8_t *cnf_end, uint8_t *hdr) {
  const uint8_t *cur = lb_skip_ws_comments(cnf_ptr, cnf_end);
  if (cur == cnf_end || *cur != 112u) return 0ULL;
  if (!lb_skip_ws1(&cur, cur + 1, cnf_end)) return 0ULL;
  if ((size_t)(cnf_end - cur) < 3u) return 0ULL;
  if (cur[0] != 99u || cur[1] != 110u || cur[2] != 102u) return 0ULL;
  if (!lb_skip_ws1(&cur, cur + 3, cnf_end)) return 0ULL;
  uint64_t mv = 0ULL, nc = 0ULL;
  if (!lb_read_dimacs_nat(&mv, &cur, cur, cnf_end)) return 0ULL;
  if (!lb_skip_ws1(&cur, cur, cnf_end)) return 0ULL;
  if (!lb_read_dimacs_nat(&nc, &cur, cur, cnf_end)) return 0ULL;
  lb_wr64(hdr + 0, mv);
  lb_wr64(hdr + 8, nc);
  lb_wr64(hdr + 72, (uint64_t)(uintptr_t)cur);
  return 1ULL;
}

uint64_t lb_parse_dimacs_body(const uint8_t *cnf_end, uint8_t *hdr) {
  uint64_t mv = lb_rd64(hdr + 0);
  uint64_t nc = lb_rd64(hdr + 8);
  uint8_t *cb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 48);
  uint8_t *plim = (uint8_t *)(uintptr_t)lb_rd64(hdr + 56);
  uint8_t *pcur = (uint8_t *)(uintptr_t)lb_rd64(hdr + 64);
  const uint8_t *cur = (const uint8_t *)(uintptr_t)lb_rd64(hdr + 72);

  for (uint64_t cid = 1ULL; cid <= nc; cid++) {
    uint8_t *wcur = pcur;
    for (;;) {
      cur = lb_skip_ws_comments(cur, cnf_end);
      if (cur == cnf_end || wcur == plim) return 0ULL;
      if (*cur == 45u) {
        uint64_t v = 0ULL;
        if (!lb_read_dimacs_nat(&v, &cur, cur + 1, cnf_end)) return 0ULL;
        if (v == 0ULL || v > mv) return 0ULL;
        lb_wr32s(wcur, (int32_t)(-(int64_t)v));
        wcur += 4;
      } else {
        uint64_t v = 0ULL;
        if (!lb_read_dimacs_nat(&v, &cur, cur, cnf_end)) return 0ULL;
        if (v == 0ULL) {
          lb_wr32s(wcur, 0);
          wcur += 4;
          lb_wr64(cb + (cid << 3), (uint64_t)(uintptr_t)pcur);
          pcur = wcur;
          break;
        }
        if (v > mv) return 0ULL;
        lb_wr32s(wcur, (int32_t)v);
        wcur += 4;
      }
    }
  }
  cur = lb_skip_ws_comments(cur, cnf_end);
  if (cur != cnf_end) return 0ULL;
  lb_wr64(hdr + 64, (uint64_t)(uintptr_t)pcur);
  return 1ULL;
}

uint64_t lb_read_add_lits(uint8_t *hdr, const uint8_t *prf_end) {
  uint64_t mv = lb_rd64(hdr + 0);
  uint8_t *plim = (uint8_t *)(uintptr_t)lb_rd64(hdr + 56);
  uint8_t *pcur0 = (uint8_t *)(uintptr_t)lb_rd64(hdr + 64);
  const uint8_t *cur = (const uint8_t *)(uintptr_t)lb_rd64(hdr + 72);
  uint8_t *wcur = pcur0;

  for (;;) {
    if (wcur == plim) return 0ULL;
    uint64_t u = 0ULL;
    if (!lb_read_leb128(&u, &cur, cur, prf_end)) return 0ULL;
    if (u == 0ULL) {
      lb_wr32s(wcur, 0);
      uint8_t *wcur2 = wcur + 4;
      lb_wr64(hdr + 64, (uint64_t)(uintptr_t)wcur2);
      lb_wr64(hdr + 72, (uint64_t)(uintptr_t)cur);
      return (wcur == pcur0) ? 2ULL : 1ULL;
    }
    uint64_t v = u >> 1;
    if (v == 0ULL || v > mv) return 0ULL;
    uint64_t mask = 0ULL - (u & 1ULL);
    uint64_t lit = (v ^ mask) - mask;
    lb_wr32s(wcur, (int32_t)lit);
    wcur += 4;
  }
}

uint64_t lb_rat_exhaustive(
    uint8_t *hdr, int64_t neg_pivot, const uint8_t *rat_start, const uint8_t *prf_end) {
  uint64_t cap = lb_rd64(hdr + 16);
  uint8_t *cb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 48);
  for (uint64_t k = 1ULL; k < cap; k++) {
    const uint8_t *cptr = (const uint8_t *)(uintptr_t)lb_rd64(cb + (k << 3));
    if (!cptr) continue;
    int has_np = 0;
    for (const uint8_t *q = cptr;; q += 4) {
      int32_t lit32 = lb_rd32s(q);
      if (lit32 == 0) break;
      if ((int64_t)lit32 == neg_pivot) {
        has_np = 1;
        break;
      }
    }
    if (has_np) {
      uint64_t target = (k << 1) + 1ULL;
      const uint8_t *hp = rat_start;
      for (;;) {
        uint64_t u = 0ULL;
        if (!lb_read_leb128(&u, &hp, hp, prf_end)) return 0ULL;
        if (u == 0ULL) return 0ULL;
        if (u == target) break;
      }
    }
  }
  return 1ULL;
}

uint64_t lb_rat_check(
    uint8_t *hdr, int64_t pivot, uint8_t *te_base,
    const uint8_t *rat_start, const uint8_t *prf_end) {
  uint64_t cap = lb_rd64(hdr + 16);
  int8_t *vb = (int8_t *)(uintptr_t)lb_rd64(hdr + 24);
  uint8_t *tb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 32);
  uint8_t *tlim = (uint8_t *)(uintptr_t)lb_rd64(hdr + 40);
  uint8_t *cb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 48);
  int64_t npiv = -pivot;
  const uint8_t *p = rat_start;

  for (;;) {
    uint64_t u = 0ULL;
    const uint8_t *p2 = NULL;
    if (!lb_read_leb128(&u, &p2, p, prf_end)) return 0ULL;
    if (u == 0ULL) {
      if (!lb_rat_exhaustive(hdr, npiv, rat_start, prf_end)) return 0ULL;
      lb_backtrack(vb, tb, te_base);
      lb_wr64(hdr + 72, (uint64_t)(uintptr_t)p2);
      return 1ULL;
    }
    if ((u & 1ULL) == 0ULL) {
      uint64_t aid = u >> 1;
      if (aid >= cap || lb_rd64(cb + (aid << 3)) == 0ULL) return 0ULL;
      p = p2;
    } else {
      uint64_t rid = u >> 1;
      if (rid >= cap) return 0ULL;
      const uint8_t *dls = (const uint8_t *)(uintptr_t)lb_rd64(cb + (rid << 3));
      if (!dls) return 0ULL;
      uint8_t *t = te_base;
      int taut = 0;
      for (const uint8_t *q = dls;; q += 4) {
        int32_t lit32 = lb_rd32s(q);
        if (lit32 == 0) break;
        int64_t lit = (int64_t)lit32;
        if (lit == npiv) continue;
        uint64_t idx;
        int64_t val;
        lb_assigned_lit(vb, lit, &idx, &val);
        if (val < 0) continue;
        if (val > 0) {
          lb_backtrack(vb, te_base, t);
          taut = 1;
          break;
        }
        if (!lb_assign_lit_checked(vb, tlim, &t, -lit, idx)) return 0ULL;
      }
      if (taut) {
        p = p2;
        continue;
      }
      const uint8_t *hp = p2;
      for (;;) {
        uint64_t hu = 0ULL;
        const uint8_t *hp2 = NULL;
        if (!lb_read_leb128(&hu, &hp2, hp, prf_end)) return 0ULL;
        if (hu == 0ULL || (hu & 1ULL) != 0ULL) return 0ULL;
        uint64_t haid = hu >> 1;
        if (haid >= cap) return 0ULL;
        const uint8_t *hals = (const uint8_t *)(uintptr_t)lb_rd64(cb + (haid << 3));
        if (!hals) return 0ULL;
        int64_t unit = 0;
        if (!lb_rup_inner(vb, tlim, hals, &t, &unit)) return 0ULL;
        if (unit == 0) {
          lb_backtrack(vb, te_base, t);
          p = hp2;
          break;
        }
        hp = hp2;
      }
    }
  }
}

static uint64_t lb_consume_hints(
    uint8_t *hdr, uint64_t id, int8_t *vb, uint8_t *tb, uint8_t *cte,
    uint8_t *cb, const uint8_t *p, const uint8_t *prf_end) {
  for (;;) {
    uint64_t u = 0ULL;
    const uint8_t *p2 = NULL;
    if (!lb_read_leb128(&u, &p2, p, prf_end)) return 0ULL;
    if (u == 0ULL) {
      lb_backtrack(vb, tb, cte);
      lb_wr64(hdr + 72, (uint64_t)(uintptr_t)p2);
      return 1ULL;
    }
    if ((u & 1ULL) != 0ULL) return 0ULL;
    uint64_t aid = u >> 1;
    if (aid >= id || lb_rd64(cb + (aid << 3)) == 0ULL) return 0ULL;
    p = p2;
  }
}

uint64_t lb_rup_check(uint8_t *hdr, uint64_t id, const uint8_t *c_ptr, const uint8_t *prf_end) {
  int8_t *vb = (int8_t *)(uintptr_t)lb_rd64(hdr + 24);
  uint8_t *tb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 32);
  uint8_t *tlim = (uint8_t *)(uintptr_t)lb_rd64(hdr + 40);
  uint8_t *cb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 48);
  const uint8_t *cur0 = (const uint8_t *)(uintptr_t)lb_rd64(hdr + 72);

  uint8_t *te = tb;
  for (const uint8_t *l = c_ptr;; l += 4) {
    int32_t lit32 = lb_rd32s(l);
    if (lit32 == 0) break;
    int64_t lit = (int64_t)lit32;
    uint64_t idx;
    int64_t val;
    lb_assigned_lit(vb, lit, &idx, &val);
    if (val < 0) continue;
    if (val > 0) {
      return lb_consume_hints(hdr, id, vb, tb, te, cb, cur0, prf_end);
    }
    if (!lb_assign_lit_checked(vb, tlim, &te, -lit, idx)) return 0ULL;
  }

  const uint8_t *p = cur0;
  for (;;) {
    uint64_t u = 0ULL;
    const uint8_t *p2 = NULL;
    if (!lb_read_leb128(&u, &p2, p, prf_end)) return 0ULL;
    if (u == 0ULL) {
      if (p != cur0) return 0ULL;
      int32_t piv32 = lb_rd32s(c_ptr);
      if (piv32 == 0) return 0ULL;
      if (!lb_rat_exhaustive(hdr, -(int64_t)piv32, p, prf_end)) return 0ULL;
      lb_backtrack(vb, tb, te);
      lb_wr64(hdr + 72, (uint64_t)(uintptr_t)p2);
      return 1ULL;
    }
    if ((u & 1ULL) != 0ULL) {
      int32_t piv32 = lb_rd32s(c_ptr);
      if (piv32 == 0) return 0ULL;
      return lb_rat_check(hdr, (int64_t)piv32, te, p, prf_end);
    }
    uint64_t aid = u >> 1;
    if (aid >= id) return 0ULL;
    const uint8_t *als = (const uint8_t *)(uintptr_t)lb_rd64(cb + (aid << 3));
    if (!als) return 0ULL;
    int64_t unit = 0;
    if (!lb_rup_inner(vb, tlim, als, &te, &unit)) return 0ULL;
    if (unit == 0) {
      return lb_consume_hints(hdr, id, vb, tb, te, cb, p2, prf_end);
    }
    p = p2;
  }
}

uint64_t lb_check_prf(uint8_t *hdr, const uint8_t *prf_end) {
  uint64_t nc = lb_rd64(hdr + 8);
  uint64_t cap = lb_rd64(hdr + 16);
  uint8_t *cb = (uint8_t *)(uintptr_t)lb_rd64(hdr + 48);

  for (;;) {
    const uint8_t *cur = (const uint8_t *)(uintptr_t)lb_rd64(hdr + 72);
    if (cur == prf_end) return 0ULL;
    uint8_t tag = *cur++;
    if (tag == 97u) {
      uint64_t uid = 0ULL;
      const uint8_t *cur2 = NULL;
      if (!lb_read_leb128(&uid, &cur2, cur, prf_end)) return 0ULL;
      if ((uid & 1ULL) != 0ULL) return 0ULL;
      uint64_t id = uid >> 1;
      if (id <= nc || id >= cap) return 0ULL;
      uint8_t *slot = cb + (id << 3);
      if (lb_rd64(slot) != 0ULL) return 0ULL;
      lb_wr64(hdr + 72, (uint64_t)(uintptr_t)cur2);
      const uint8_t *c_ptr = (const uint8_t *)(uintptr_t)lb_rd64(hdr + 64);
      uint64_t lstat = lb_read_add_lits(hdr, prf_end);
      if (lstat == 0ULL) return 0ULL;
      if (lb_rup_check(hdr, id, c_ptr, prf_end) == 0ULL) return 0ULL;
      if (lstat == 2ULL) return 1ULL;
      lb_wr64(slot, (uint64_t)(uintptr_t)c_ptr);
    } else if (tag == 100u) {
      const uint8_t *dcur = cur;
      for (;;) {
        uint64_t u = 0ULL;
        const uint8_t *dcur2 = NULL;
        if (!lb_read_leb128(&u, &dcur2, dcur, prf_end)) return 0ULL;
        if (u == 0ULL) {
          lb_wr64(hdr + 72, (uint64_t)(uintptr_t)dcur2);
          break;
        }
        if ((u & 1ULL) != 0ULL) return 0ULL;
        uint64_t did = u >> 1;
        if (did == 0ULL || did >= cap) return 0ULL;
        uint8_t *slot = cb + (did << 3);
        if (lb_rd64(slot) == 0ULL) return 0ULL;
        lb_wr64(slot, 0ULL);
        dcur = dcur2;
      }
    } else {
      return 0ULL;
    }
  }
}

uint64_t lrat_check_bytes(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    const uint8_t *prf_ptr, uint64_t prf_len,
    uint8_t *work_ptr, uint64_t work_len) {
  if (work_len < 128ULL) return 0ULL;
  const uint8_t *cnf_end = cnf_ptr + cnf_len;
  const uint8_t *prf_end = prf_ptr + prf_len;
  if (!lb_parse_dimacs_header(cnf_ptr, cnf_end, work_ptr)) return 0ULL;
  uint64_t mv = lb_rd64(work_ptr + 0);
  uint64_t nc = lb_rd64(work_ptr + 8);
  uint64_t v_bytes = (mv + 8ULL) & ~7ULL;
  uint64_t t_raw = (mv + 1ULL) << 2;
  uint64_t t_bytes = (t_raw + 7ULL) & ~7ULL;
  uint64_t fixed = 80ULL + v_bytes + t_bytes;
  if (work_len < fixed) return 0ULL;
  uint64_t rem = work_len - fixed;
  uint64_t c_half = rem >> 4;
  uint64_t want = nc + (prf_len & 268435455ULL) + 32ULL;
  uint64_t cap = (c_half < want) ? c_half : want;
  if (cap <= nc) return 0ULL;
  uint8_t *vb = work_ptr + 80ULL;
  uint8_t *tb = vb + v_bytes;
  uint8_t *tlim = tb + t_raw;
  uint8_t *cb = tb + t_bytes;
  uint64_t cb_bytes = cap << 3;
  uint8_t *pbase = cb + cb_bytes;
  uint64_t pool_bytes = (rem - cb_bytes) & ~3ULL;
  uint8_t *plim = pbase + pool_bytes;
  memset(vb, 0, (size_t)(mv + 1ULL));
  memset(cb, 0, (size_t)cb_bytes);
  lb_wr64(work_ptr + 16, cap);
  lb_wr64(work_ptr + 24, (uint64_t)(uintptr_t)vb);
  lb_wr64(work_ptr + 32, (uint64_t)(uintptr_t)tb);
  lb_wr64(work_ptr + 40, (uint64_t)(uintptr_t)tlim);
  lb_wr64(work_ptr + 48, (uint64_t)(uintptr_t)cb);
  lb_wr64(work_ptr + 56, (uint64_t)(uintptr_t)plim);
  lb_wr64(work_ptr + 64, (uint64_t)(uintptr_t)pbase);
  if (!lb_parse_dimacs_body(cnf_end, work_ptr)) return 0ULL;
  lb_wr64(work_ptr + 72, (uint64_t)(uintptr_t)prf_ptr);
  return lb_check_prf(work_ptr, prf_end);
}
