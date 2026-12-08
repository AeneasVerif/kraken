/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Sundance.Check.Header
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
meta import LeanQbe.T.Examples.Sundance.Check.Header

/-!
# Sundance BV Polynomial (`BVP1` 64-bit) & SAT (`subLrat`) Dispatchers (`SubBvpLrat`)

Extended C0 implementations of:
- `sc_check_sub_bvp`: routes STRICTLY by `StepOp.subBvp` (`0x0085`, `flags = 0`) — NEVER by
  sniffing `"BVP1"` magic bytes (disambiguating 64-bit `GrindCheckers.BvPoly` from 32-bit
  `Bitblast`). Reuses verified `bvpoly_width_mask`, `bvpoly_poly_end`, `bvpoly_mul_acc`,
  `bvpoly_sort`, `bvpoly_check_zero`, and `bvpoly_check_bytes` with zero duplicated logic.
- `sc_check_sub_lrat`: checks `StepOp.subLrat` (`0x0083`, `flags = 0`), validates `LitMap`,
  parses DIMACS via verified `lb_parse_dimacs_header` + exact clause-entailment check against
  verified premise facts, and invokes verified `lrat_check_bytes`.

Zero recursion, `<= 6` arguments per function, strictly data-pure public interface.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.SubBvpLrat

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! sub_bvp_lrat "
#include \"sundance_check_internal.h\"

extern u64 sc_align8(u64 n);
extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_rd64(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx);
extern u64 sc_check_prob_typed(u64 prob_ptr, u64 upto);
extern u64 sc_unwrap_not(u64 prob_ptr, u64 node_off, u64 tid);

extern u64 bvpoly_width_mask(u64 width);
extern u64 bvpoly_poly_end(const u64 *buf, u64 buflen, u64 pos);
extern u64 bvpoly_mul_acc(const u64 *p1, const u64 *p2, u64 *work,
                          u64 cap, u64 acc_len, u64 sign);
extern u64 bvpoly_sort(u64 *work, u64 cap, u64 n);
extern u64 bvpoly_check_zero(const u64 *work, u64 cap, u64 n, u64 mask);
extern u64 bvpoly_check_bytes(const u8 *prob, u64 plen, const u8 *cert, u64 clen,
                              u8 *work, u64 wlen);

extern u64 lb_parse_dimacs_header(u64 cnf_ptr, u64 cnf_end, u64 hdr);
extern u64 lrat_check_bytes(u64 cnf_ptr, u64 cnf_len, u64 prf_ptr, u64 prf_len,
                            u64 work_ptr, u64 work_len);

u64 sc_bv_read_monom(u64 prob_ptr, u64 root_tid, u64 vmap_ptr,
                     u64 n_vars, u64 stk_ptr, u64 out_ptr) {
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  u64 *stk = (u64 *)stk_ptr;
  u64 *out = (u64 *)out_ptr;
  u64 coeff = 1ULL;
  u64 m0 = 0ULL;
  u64 m1 = 0ULL;
  stk[0] = root_tid;
  u64 sp = 1ULL;
  u64 budget = 128ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u64 tid = stk[sp];
    u64 matched = 0ULL;
    u64 v = 0ULL;
    while (v < n_vars) {
      if (sc_rd32(vmap_ptr, (1ULL + v) * 4ULL) == tid) {
        if (v < 8ULL) {
          m0 = m0 + (1ULL << (v * 8ULL));
        } else {
          m1 = m1 + (1ULL << ((v - 8ULL) * 8ULL));
        }
        if (((m0 | m1) & 0x8080808080808080ULL) != 0ULL) { return 0ULL; }
        matched = 1ULL;
        v = n_vars;
      } else {
        v = v + 1ULL;
      }
    }
    if (matched == 0ULL) {
      u64 rec = node_off + tid * 16ULL;
      u64 a0 = sc_rd32(prob_ptr, rec);
      u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
      u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
      u64 op = w2 & 0xFFFFULL;
      u64 ar = w2 >> 16ULL;
      if (ar == SC_AR_LITERAL && op == SC_OP_BV_LIT) {
        if (a1 == 0ULL) {
          coeff = 0ULL;
        } else if (a0 < n_lit) {
          coeff = coeff * sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
        } else {
          return 0ULL;
        }
      } else if (ar == SC_AR_INLINE1 && op == SC_OP_BV_NEG) {
        if (sp >= 32ULL) { return 0ULL; }
        coeff = coeff * 0xFFFFFFFFFFFFFFFFULL;
        stk[sp] = a0;
        sp = sp + 1ULL;
      } else if (ar == SC_AR_INLINE2 && op == SC_OP_BV_MUL) {
        if (sp + 2ULL > 32ULL) { return 0ULL; }
        stk[sp] = a0;
        stk[sp + 1ULL] = a1;
        sp = sp + 2ULL;
      } else {
        return 0ULL;
      }
    }
  }
  if (sp != 0ULL) { return 0ULL; }
  out[0] = coeff;
  out[1] = m0;
  out[2] = m1;
  return 1ULL;
}

u64 sc_bv_accum_expr(u64 prob_ptr, u64 root_tid, u64 sign,
                     u64 vmap_ptr, u64 nv_and_cap, u64 scratch_ptr) {
  u64 n_vars = nv_and_cap & 0xFFFFFFFFULL;
  u64 cap = nv_and_cap >> 32ULL;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 *stk = (u64 *)scratch_ptr;
  u64 stk_mul = scratch_ptr + 512ULL;
  u64 *tmp_m = (u64 *)(scratch_ptr + 768ULL);
  u64 *soa = (u64 *)(scratch_ptr + 1024ULL);
  u64 acc_len = tmp_m[3];
  stk[0] = root_tid;
  stk[1] = sign;
  u64 sp = 1ULL;
  u64 budget = 256ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u64 tid = stk[sp * 2ULL];
    u64 sc = stk[sp * 2ULL + 1ULL];
    u64 is_var = 0ULL;
    u64 v = 0ULL;
    while (v < n_vars) {
      if (sc_rd32(vmap_ptr, (1ULL + v) * 4ULL) == tid) { is_var = 1ULL; v = n_vars; }
      else { v = v + 1ULL; }
    }
    u64 rec = node_off + tid * 16ULL;
    u64 a0 = sc_rd32(prob_ptr, rec);
    u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    u64 op = w2 & 0xFFFFULL;
    u64 ar = w2 >> 16ULL;
    if (is_var == 0ULL && ar == SC_AR_INLINE2 && op == SC_OP_BV_ADD) {
      if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      stk[sp * 2ULL] = a0;
      stk[sp * 2ULL + 1ULL] = sc;
      stk[(sp + 1ULL) * 2ULL] = a1;
      stk[(sp + 1ULL) * 2ULL + 1ULL] = sc;
      sp = sp + 2ULL;
    } else if (is_var == 0ULL && ar == SC_AR_INLINE2 && op == SC_OP_BV_SUB) {
      if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      stk[sp * 2ULL] = a0;
      stk[sp * 2ULL + 1ULL] = sc;
      stk[(sp + 1ULL) * 2ULL] = a1;
      stk[(sp + 1ULL) * 2ULL + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
      sp = sp + 2ULL;
    } else if (is_var == 0ULL && ar == SC_AR_INLINE1 && op == SC_OP_BV_NEG) {
      if (sp >= 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      stk[sp * 2ULL] = a0;
      stk[sp * 2ULL + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
      sp = sp + 1ULL;
    } else {
      if (acc_len >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
      if (sc_bv_read_monom(prob_ptr, tid, vmap_ptr, n_vars, stk_mul,
                           scratch_ptr + 768ULL) == 0ULL) {
        return 0xFFFFFFFFFFFFFFFFULL;
      }
      soa[acc_len] = sc * tmp_m[0];
      soa[cap + acc_len] = tmp_m[1];
      soa[2ULL * cap + acc_len] = tmp_m[2];
      acc_len = acc_len + 1ULL;
    }
  }
  if (sp != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  tmp_m[3] = acc_len;
  return acc_len;
}

u64 sc_bv_neg_poly_acc(u64 poly_ptr, u64 soa_ptr, u64 cap, u64 acc_len) {
  u64 nt = sc_rd64(poly_ptr, 0ULL);
  if (nt > cap || nt > cap - acc_len) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 *soa = (u64 *)soa_ptr;
  u64 j = 0ULL;
  while (j < nt) {
    u64 c = sc_rd64(poly_ptr, (1ULL + 3ULL * j) * 8ULL);
    u64 m0 = sc_rd64(poly_ptr, (2ULL + 3ULL * j) * 8ULL);
    u64 m1 = sc_rd64(poly_ptr, (3ULL + 3ULL * j) * 8ULL);
    soa[acc_len] = 0ULL - c;
    soa[cap + acc_len] = m0;
    soa[2ULL * cap + acc_len] = m1;
    acc_len = acc_len + 1ULL;
    j = j + 1ULL;
  }
  return acc_len;
}

u64 sc_bv_check_poly_match(u64 state_ptr, u64 tid, u64 vmap_ptr,
                           u64 nv_and_w, u64 poly_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  if (st->sub_work_len < 1088ULL) { return 0ULL; }
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  u64 scr = st->work_ptr + st->sub_work_off;
  u64 cap = (st->sub_work_len - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = sc_bv_accum_expr(st->prob_ptr, tid, 1ULL, vmap_ptr,
                             n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = sc_bv_neg_poly_acc(poly_ptr, scr + 1024ULL, cap, acc);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 sc_bv_check_diff_eq(u64 state_ptr, u64 t1_t2, u64 vmap_ptr,
                        u64 nv_and_w, u64 poly_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  if (st->sub_work_len < 1088ULL) { return 0ULL; }
  u64 t1 = t1_t2 & 0xFFFFFFFFULL;
  u64 t2 = t1_t2 >> 32ULL;
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  u64 scr = st->work_ptr + st->sub_work_off;
  u64 cap = (st->sub_work_len - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = sc_bv_accum_expr(st->prob_ptr, t1, 1ULL, vmap_ptr,
                             n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = sc_bv_accum_expr(st->prob_ptr, t2, 0xFFFFFFFFFFFFFFFFULL, vmap_ptr,
                         n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = sc_bv_neg_poly_acc(poly_ptr, scr + 1024ULL, cap, acc);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 sc_bv_lit_matches_hyp(u64 state_ptr, u64 tid, u64 is_neg_in_concl,
                          u64 vmap_ptr, u64 nv_and_w, u64 poly_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 eq_tid = tid;
  u64 want_op = SC_OP_EQ;
  if (is_neg_in_concl == 1ULL) {
    u64 inner = sc_unwrap_not(prob_ptr, node_off, tid);
    if (inner != SC_NONE_ID) {
      eq_tid = inner;
    } else {
      want_op = SC_OP_DISTINCT;
    }
  }
  u64 rec = node_off + eq_tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) != want_op || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 t1 = sc_rd32(prob_ptr, rec);
  u64 t2 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 sid = sc_rd32(prob_ptr, node_off + t1 * 16ULL + 12ULL);
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_BV) { return 0ULL; }
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL) != width) { return 0ULL; }
  if (sc_bv_check_diff_eq(state_ptr, t1 | (t2 << 32ULL), vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
    return 1ULL;
  }
  return sc_bv_check_diff_eq(state_ptr, t2 | (t1 << 32ULL), vmap_ptr, nv_and_w, poly_ptr);
}

u64 sc_bv_justify_hyp(u64 state_ptr, u64 soff, u64 vmap_ptr, u64 nv_and_w, u64 poly_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 p = 0ULL;
  while (p < np) {
    u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
    u64 ftid = (u64)facts[pid];
    if (ftid != SC_NONE_ID && ftid < st->n_prob_nodes) {
      if (sc_bv_lit_matches_hyp(state_ptr, ftid, 0ULL, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1ULL;
  }
  u64 cur = concl;
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (sc_bv_lit_matches_hyp(state_ptr, cur, 1ULL, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
      return 1ULL;
    }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      if (sc_bv_lit_matches_hyp(state_ptr, l0, 1ULL, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_bv_lit_matches_hyp(state_ptr, lk, 1ULL, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
          return 1ULL;
        }
        k = k + 1ULL;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 sc_bv_check_sop(u64 state_ptr, u64 tid, u64 vmap_ptr,
                    u64 nv_and_w, u64 bp_ptr, u64 pos_and_cnt) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  if (st->sub_work_len < 1088ULL) { return 0ULL; }
  u64 start_w = pos_and_cnt & 0xFFFFFFFFULL;
  u64 count = pos_and_cnt >> 32ULL;
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  u64 prob_ptr = st->prob_ptr;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  if (count == 1ULL) {
    u64 rec = node_off + tid * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) == SC_OP_BV_MUL && (w2 >> 16ULL) == SC_AR_INLINE2) {
      u64 e1 = sc_rd32(prob_ptr, rec);
      u64 e2 = sc_rd32(prob_ptr, rec + 4ULL);
      u64 n1 = sc_rd64(bp_ptr, start_w * 8ULL);
      u64 p2_w = start_w + 1ULL + 3ULL * n1;
      if (sc_bv_check_poly_match(state_ptr, e1, vmap_ptr, nv_and_w,
                                 bp_ptr + start_w * 8ULL) == 1ULL &&
          sc_bv_check_poly_match(state_ptr, e2, vmap_ptr, nv_and_w,
                                 bp_ptr + p2_w * 8ULL) == 1ULL) {
        return 1ULL;
      }
    }
  }
  u64 scr = st->work_ptr + st->sub_work_off;
  u64 cap = (st->sub_work_len - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = sc_bv_accum_expr(prob_ptr, tid, 1ULL, vmap_ptr,
                             n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  const u64 *bp = (const u64 *)bp_ptr;
  u64 pos = start_w;
  u64 j = 0ULL;
  while (j < count) {
    u64 n1 = sc_rd64(bp_ptr, pos * 8ULL);
    u64 p2 = pos + 1ULL + 3ULL * n1;
    u64 n2 = sc_rd64(bp_ptr, p2 * 8ULL);
    acc = bvpoly_mul_acc(bp + pos, bp + p2, soa, cap, acc, 0xFFFFFFFFFFFFFFFFULL);
    if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    pos = p2 + 1ULL + 3ULL * n2;
    j = j + 1ULL;
  }
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 sc_bv_match_goal_lit(u64 state_ptr, u64 tid, u64 is_prem_neg,
                         u64 vmap_ptr, u64 nv_and_w, u64 bp_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 eq_tid = tid;
  u64 want_op = SC_OP_EQ;
  if (is_prem_neg == 1ULL) {
    u64 inner = sc_unwrap_not(prob_ptr, node_off, tid);
    if (inner != SC_NONE_ID) {
      eq_tid = inner;
    } else {
      want_op = SC_OP_DISTINCT;
    }
  }
  u64 rec = node_off + eq_tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) != want_op || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 lhs = sc_rd32(prob_ptr, rec);
  u64 rhs = sc_rd32(prob_ptr, rec + 4ULL);
  u64 sid = sc_rd32(prob_ptr, node_off + lhs * 16ULL + 12ULL);
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_BV) { return 0ULL; }
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL) != width) { return 0ULL; }
  u64 n_lhs = sc_rd64(bp_ptr, 24ULL);
  u64 n_rhs = sc_rd64(bp_ptr, 32ULL);
  u64 pos = 6ULL;
  u64 j = 0ULL;
  while (j < n_lhs) {
    u64 n1 = sc_rd64(bp_ptr, pos * 8ULL);
    pos = pos + 1ULL + 3ULL * n1;
    u64 n2 = sc_rd64(bp_ptr, pos * 8ULL);
    pos = pos + 1ULL + 3ULL * n2;
    j = j + 1ULL;
  }
  u64 rhs_start = pos;
  if (sc_bv_check_sop(state_ptr, lhs, vmap_ptr, nv_and_w, bp_ptr,
                      6ULL | (n_lhs << 32ULL)) == 1ULL &&
      sc_bv_check_sop(state_ptr, rhs, vmap_ptr, nv_and_w, bp_ptr,
                      rhs_start | (n_rhs << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  if (sc_bv_check_sop(state_ptr, rhs, vmap_ptr, nv_and_w, bp_ptr,
                      6ULL | (n_lhs << 32ULL)) == 1ULL &&
      sc_bv_check_sop(state_ptr, lhs, vmap_ptr, nv_and_w, bp_ptr,
                      rhs_start | (n_rhs << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 sc_bv_justify_goal(u64 state_ptr, u64 soff, u64 vmap_ptr, u64 nv_and_w, u64 bp_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 p = 0ULL;
  while (p < np) {
    u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
    u64 ftid = (u64)facts[pid];
    if (ftid != SC_NONE_ID && ftid < st->n_prob_nodes) {
      if (sc_bv_match_goal_lit(state_ptr, ftid, 1ULL, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1ULL;
  }
  u64 cur = concl;
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (sc_bv_match_goal_lit(state_ptr, cur, 0ULL, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
      return 1ULL;
    }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      if (sc_bv_match_goal_lit(state_ptr, l0, 0ULL, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_bv_match_goal_lit(state_ptr, lk, 0ULL, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
          return 1ULL;
        }
        k = k + 1ULL;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 sc_check_sub_bvp(u64 state_ptr, u64 step_idx) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_words = sc_rd32(cert_ptr, 32ULL);
  u64 aux_base = sc_cert_section_off(cert_ptr, 6ULL);
  u64 aux_bytes = sc_rd32(cert_ptr, 44ULL);
  u64 soff = sc_find_step_off(cert_ptr, step_off, step_words, step_idx);
  if (soff == 0ULL) { return 0ULL; }
  u64 w0 = sc_rd32(cert_ptr, soff);
  u64 opc = w0 & 0xFFFFULL;
  u64 flags = w0 >> 16ULL;
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u64 na = sc_rd32(cert_ptr, soff + 12ULL);
  if (opc != SC_STEP_SUB_BVP || flags != 0ULL || na != 4ULL) { return 0ULL; }
  if (concl >= st->n_prob_nodes || st->sub_work_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 bp_off = sc_rd32(cert_ptr, aoff);
  u64 bp_len = sc_rd32(cert_ptr, aoff + 4ULL);
  u64 bc_off = sc_rd32(cert_ptr, aoff + 8ULL);
  u64 bc_len = sc_rd32(cert_ptr, aoff + 12ULL);
  if (bp_off > aux_bytes || bp_len > aux_bytes - bp_off) { return 0ULL; }
  if (bc_off > aux_bytes || bc_len > aux_bytes - bc_off) { return 0ULL; }
  if ((bp_len & 7ULL) != 0ULL || (bc_len & 7ULL) != 0ULL || bp_len < 48ULL) { return 0ULL; }
  if (!(bp_off + bp_len <= bc_off || bc_off + bc_len <= bp_off)) { return 0ULL; }
  u64 bp_ptr = cert_ptr + aux_base + bp_off;
  u64 bc_ptr = cert_ptr + aux_base + bc_off;
  if (sc_rd64(bp_ptr, 0ULL) != SC_BVP1_MAGIC) { return 0ULL; }
  u64 width = sc_rd64(bp_ptr, 8ULL);
  if (bvpoly_width_mask(width) == 0ULL) { return 0ULL; }
  u64 mode = sc_rd64(bp_ptr, 16ULL);
  u64 n_lhs = sc_rd64(bp_ptr, 24ULL);
  u64 n_rhs = sc_rd64(bp_ptr, 32ULL);
  u64 n_hyps = sc_rd64(bp_ptr, 40ULL);
  if (mode > 1ULL) { return 0ULL; }
  if (mode == 1ULL && (n_lhs != 0ULL || n_rhs != 0ULL)) { return 0ULL; }
  u64 pwords = bp_len >> 3ULL;
  if (n_lhs > pwords || n_rhs > pwords || n_hyps > pwords) { return 0ULL; }
  const u64 *bp = (const u64 *)bp_ptr;
  u64 pos = 6ULL;
  u64 i = 0ULL;
  while (i < n_lhs + n_rhs) {
    pos = bvpoly_poly_end(bp, pwords, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    pos = bvpoly_poly_end(bp, pwords, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    i = i + 1ULL;
  }
  u64 hyps_start = pos;
  i = 0ULL;
  while (i < n_hyps) {
    pos = bvpoly_poly_end(bp, pwords, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    i = i + 1ULL;
  }
  if (pos != pwords) { return 0ULL; }
  u64 end_ab = (bp_off + bp_len > bc_off + bc_len) ? (bp_off + bp_len) : (bc_off + bc_len);
  u64 vmap_off = sc_align8(end_ab);
  if (vmap_off > aux_bytes || 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 vmap_ptr = cert_ptr + aux_base + vmap_off;
  u64 n_vars = sc_rd32(vmap_ptr, 0ULL);
  if (n_vars > 16ULL || (1ULL + n_vars) * 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 vtid = sc_rd32(vmap_ptr, (1ULL + v) * 4ULL);
    if (vtid >= st->n_prob_nodes) { return 0ULL; }
    u64 vsid = sc_rd32(prob_ptr, node_off + vtid * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + vsid * 16ULL + 4ULL) != SC_SORT_BV) { return 0ULL; }
    if (sc_rd32(prob_ptr, sort_off + vsid * 16ULL + 8ULL) != width) { return 0ULL; }
    v = v + 1ULL;
  }
  u64 nv_and_w = n_vars | (width << 8ULL);
  pos = hyps_start;
  i = 0ULL;
  while (i < n_hyps) {
    if (sc_bv_justify_hyp(state_ptr, soff, vmap_ptr, nv_and_w, bp_ptr + pos * 8ULL) == 0ULL) {
      return 0ULL;
    }
    pos = bvpoly_poly_end(bp, pwords, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    i = i + 1ULL;
  }
  if (mode == 0ULL) {
    if (sc_bv_justify_goal(state_ptr, soff, vmap_ptr, nv_and_w, bp_ptr) == 0ULL) {
      return 0ULL;
    }
  }
  return bvpoly_check_bytes((const u8 *)bp_ptr, bp_len, (const u8 *)bc_ptr, bc_len,
                            (u8 *)(st->work_ptr + st->sub_work_off), st->sub_work_len);
}

u64 sc_lrat_is_ws(u64 b) {
  if (b == 32ULL || (b >= 9ULL && b <= 13ULL)) { return 1ULL; }
  return 0ULL;
}

u64 sc_lrat_skip_ws_comments(u64 ptr, u64 end) {
  u64 in_c = 0ULL;
  while (ptr < end) {
    u64 b = (u64)(*((const u8 *)ptr));
    if (in_c == 1ULL) {
      ptr = ptr + 1ULL;
      if (b == 10ULL) { in_c = 0ULL; }
    } else if (sc_lrat_is_ws(b) == 1ULL) {
      ptr = ptr + 1ULL;
    } else if (b == 99ULL) {
      in_c = 1ULL;
      ptr = ptr + 1ULL;
    } else {
      return ptr;
    }
  }
  return ptr;
}

u64 sc_lrat_parse_nat(u64 ptr, u64 end, u64 out_ptr) {
  if (ptr >= end) { return 0ULL; }
  u64 b = (u64)(*((const u8 *)ptr));
  if (b < 48ULL || b > 57ULL) { return 0ULL; }
  u64 acc = b - 48ULL;
  ptr = ptr + 1ULL;
  while (ptr < end) {
    b = (u64)(*((const u8 *)ptr));
    if (b >= 48ULL && b <= 57ULL) {
      acc = acc * 10ULL + (b - 48ULL);
      if (acc >= 0x10000000ULL) { return 0ULL; }
      ptr = ptr + 1ULL;
    } else if (sc_lrat_is_ws(b) == 1ULL) {
      u64 *out = (u64 *)out_ptr;
      out[0] = acc;
      out[1] = ptr;
      return 1ULL;
    } else {
      return 0ULL;
    }
  }
  u64 *out = (u64 *)out_ptr;
  out[0] = acc;
  out[1] = ptr;
  return 1ULL;
}

u64 sc_lrat_parse_clause(u64 ptr, u64 end, u64 mv, u64 cl_buf, u64 cl_cap, u64 out_ptr) {
  u64 *cl = (u64 *)cl_buf;
  u64 *out = (u64 *)out_ptr;
  u64 n = 0ULL;
  while (ptr < end) {
    ptr = sc_lrat_skip_ws_comments(ptr, end);
    if (ptr >= end) { return 0ULL; }
    u64 b = (u64)(*((const u8 *)ptr));
    u64 is_neg = 0ULL;
    if (b == 45ULL) {
      is_neg = 1ULL;
      ptr = ptr + 1ULL;
    }
    if (sc_lrat_parse_nat(ptr, end, out_ptr) == 0ULL) { return 0ULL; }
    u64 v = out[0];
    ptr = out[1];
    if (is_neg == 0ULL && v == 0ULL) {
      out[0] = n;
      out[1] = ptr;
      return 1ULL;
    }
    if (v < 1ULL || v > mv || n >= cl_cap) { return 0ULL; }
    cl[n] = (v << 1ULL) | is_neg;
    n = n + 1ULL;
  }
  return 0ULL;
}

u64 sc_lrat_lit_in_clause(u64 prob_ptr, u64 node_off, u64 lm_ptr,
                          u64 n_lits, u64 cl_info, u64 tid) {
  u64 *info = (u64 *)cl_info;
  u64 *cl = (u64 *)info[0];
  u64 n_cl = info[1];
  u64 inner = sc_unwrap_not(prob_ptr, node_off, tid);
  u64 i = 0ULL;
  while (i < n_cl) {
    u64 code = cl[i];
    u64 v = code >> 1ULL;
    u64 is_neg = code & 1ULL;
    u64 j = 0ULL;
    while (j < n_lits) {
      if (sc_rd32(lm_ptr, j * 8ULL) == v) {
        u64 m_tid = sc_rd32(lm_ptr, j * 8ULL + 4ULL);
        if (is_neg == 0ULL && m_tid == tid) { return 1ULL; }
        if (is_neg == 1ULL && inner != SC_NONE_ID && m_tid == inner) { return 1ULL; }
        j = n_lits;
      } else {
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  return 0ULL;
}

u64 sc_lrat_formula_entails_cl(u64 prob_ptr, u64 node_off, u64 pool_off,
                               u64 lm_ptr, u64 n_lits_and_info, u64 tid) {
  u64 *pair = (u64 *)n_lits_and_info;
  u64 n_lits = pair[2];
  if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits, n_lits_and_info, tid) == 1ULL) {
    return 1ULL;
  }
  u64 rec = node_off + tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (op == SC_OP_OR) {
    if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 n_pool = sc_rd32(prob_ptr, 20ULL);
      if (po > n_pool || len > n_pool - po) { return 0ULL; }
      u64 k = 0ULL;
      while (k < len) {
        u64 dk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                  n_lits_and_info, dk) == 0ULL) {
          return 0ULL;
        }
        k = k + 1ULL;
      }
      return 1ULL;
    }
    if (ar == SC_AR_INLINE2) {
      u64 cur = tid;
      u64 budget = 1024ULL;
      while (budget > 0ULL) {
        budget = budget - 1ULL;
        u64 crec = node_off + cur * 16ULL;
        u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
        if ((cw2 & 0xFFFFULL) == SC_OP_OR && (cw2 >> 16ULL) == SC_AR_INLINE2) {
          u64 l0 = sc_rd32(prob_ptr, crec);
          if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                    n_lits_and_info, l0) == 0ULL) {
            return 0ULL;
          }
          cur = sc_rd32(prob_ptr, crec + 4ULL);
        } else {
          return sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                       n_lits_and_info, cur);
        }
      }
      return 0ULL;
    }
  }
  if (op == SC_OP_AND) {
    if (ar == SC_AR_INLINE2) {
      u64 c0 = sc_rd32(prob_ptr, rec);
      u64 c1 = sc_rd32(prob_ptr, rec + 4ULL);
      if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                n_lits_and_info, c0) == 1ULL) {
        return 1ULL;
      }
      if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                n_lits_and_info, c1) == 1ULL) {
        return 1ULL;
      }
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 n_pool = sc_rd32(prob_ptr, 20ULL);
      if (po > n_pool || len > n_pool - po) { return 0ULL; }
      u64 k = 0ULL;
      while (k < len) {
        u64 ck = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits,
                                  n_lits_and_info, ck) == 1ULL) {
          return 1ULL;
        }
        k = k + 1ULL;
      }
    }
  }
  return 0ULL;
}

u64 sc_check_sub_lrat(u64 state_ptr, u64 step_idx) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_words = sc_rd32(cert_ptr, 32ULL);
  u64 aux_base = sc_cert_section_off(cert_ptr, 6ULL);
  u64 aux_bytes = sc_rd32(cert_ptr, 44ULL);
  u64 soff = sc_find_step_off(cert_ptr, step_off, step_words, step_idx);
  if (soff == 0ULL) { return 0ULL; }
  u64 w0 = sc_rd32(cert_ptr, soff);
  u64 opc = w0 & 0xFFFFULL;
  u64 flags = w0 >> 16ULL;
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u64 na = sc_rd32(cert_ptr, soff + 12ULL);
  if (opc != SC_STEP_SUB_LRAT || flags != 0ULL || na != 6ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 lm_off = sc_rd32(cert_ptr, aoff);
  u64 n_lits = sc_rd32(cert_ptr, aoff + 4ULL);
  u64 dim_off = sc_rd32(cert_ptr, aoff + 8ULL);
  u64 dim_len = sc_rd32(cert_ptr, aoff + 12ULL);
  u64 lrat_off = sc_rd32(cert_ptr, aoff + 16ULL);
  u64 lrat_len = sc_rd32(cert_ptr, aoff + 20ULL);
  if (n_lits > SC_MAX_COUNT || lm_off > aux_bytes || n_lits * 8ULL > aux_bytes - lm_off) {
    return 0ULL;
  }
  if (dim_off > aux_bytes || dim_len > aux_bytes - dim_off) { return 0ULL; }
  if (lrat_off > aux_bytes || lrat_len > aux_bytes - lrat_off) { return 0ULL; }
  if (!(dim_off + dim_len <= lrat_off || lrat_off + lrat_len <= dim_off)) { return 0ULL; }
  if (st->sub_work_len < 256ULL) { return 0ULL; }
  u64 lm_ptr = cert_ptr + aux_base + lm_off;
  u64 i = 0ULL;
  while (i < n_lits) {
    u64 v = sc_rd32(lm_ptr, i * 8ULL);
    u64 tid = sc_rd32(lm_ptr, i * 8ULL + 4ULL);
    if (v == 0ULL || tid >= st->n_prob_nodes) { return 0ULL; }
    u64 j = 0ULL;
    while (j < i) {
      if (sc_rd32(lm_ptr, j * 8ULL) == v) { return 0ULL; }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 dim_ptr = cert_ptr + aux_base + dim_off;
  u64 dim_end = dim_ptr + dim_len;
  u64 lrat_ptr = cert_ptr + aux_base + lrat_off;
  u64 scr = st->work_ptr + st->sub_work_off;
  if (lb_parse_dimacs_header(dim_ptr, dim_end, scr) == 0ULL) { return 0ULL; }
  u64 *hdr = (u64 *)scr;
  u64 mv = hdr[0];
  u64 nc = hdr[1];
  u64 cur_ptr = hdr[9];
  u64 out_ptr = scr + 80ULL;
  u64 *info = (u64 *)(scr + 96ULL);
  u64 cl_buf = scr + 128ULL;
  u64 cl_cap = (st->sub_work_len - 128ULL) >> 3ULL;
  if (cl_cap == 0ULL) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 ci = 0ULL;
  while (ci < nc) {
    if (sc_lrat_parse_clause(cur_ptr, dim_end, mv, cl_buf, cl_cap, out_ptr) == 0ULL) {
      return 0ULL;
    }
    u64 *out = (u64 *)out_ptr;
    u64 n_cl = out[0];
    cur_ptr = out[1];
    info[0] = cl_buf;
    info[1] = n_cl;
    info[2] = n_lits;
    u64 entailed = 0ULL;
    u64 p = 0ULL;
    while (p < np && entailed == 0ULL) {
      u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
      u64 ftid = (u64)facts[pid];
      if (ftid != SC_NONE_ID && ftid < st->n_prob_nodes) {
        if (sc_lrat_formula_entails_cl(prob_ptr, node_off, pool_off,
                                       lm_ptr, scr + 96ULL, ftid) == 1ULL) {
          entailed = 1ULL;
        }
      }
      p = p + 1ULL;
    }
    if (entailed == 0ULL) { return 0ULL; }
    ci = ci + 1ULL;
  }
  if (sc_lrat_skip_ws_comments(cur_ptr, dim_end) != dim_end) { return 0ULL; }
  return lrat_check_bytes(dim_ptr, dim_len, lrat_ptr, lrat_len, scr, st->sub_work_len);
}
"

end

end LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
