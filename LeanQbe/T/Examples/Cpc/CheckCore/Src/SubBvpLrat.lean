/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared BV Polynomial (`BVP1` 64-Bit) & SAT (`subLrat`) Dispatchers
  (`Cpc.CheckCore.Src.SubBvpLrat`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function, `0` recursion, `0` per-step
typing rescans) sub-checker dispatchers over `CpcState` and combined `PROB ‖ CERT.NODEX` /
`PROB.LIT ‖ CERT.LITX`:

- `cpc_check_sub_bvp` (`0x0085`, `flags = 0`): routes STRICTLY by `StepOp.subBvp` (NEVER sniffing
  `"BVP1"` magic bytes!) and links directly to verified `bvpoly_width_mask`, `bvpoly_poly_end`,
  `bvpoly_mul_acc`, `bvpoly_sort`, `bvpoly_check_zero`, and `bvpoly_check_bytes`.
- `cpc_check_sub_lrat` (`0x0083`, `flags = 0`): validates `LitMap` across `PROB ‖ CERT.NODEX`,
  parses DIMACS via verified `lb_parse_dimacs_header` + clause-entailment check against live
  premise facts, calls verified `lrat_check_bytes`, and returns `{0, 1}` as a regular step rule
  (closing the legacy early-return scope-depth bypass bug).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk

public section

run_cmd elabProjectC0 (postlude := true) `cpc_sub_bvp_lrat "
#include \"cpc_rules_internal.h\"

extern u32 cpc_rd_u8(u64 base, u64 byte_off);
extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_rd_u64(u64 base, u64 qword_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_unwrap_not(u64 in0_ptr, u64 cert_ptr, u32 tid);
extern u64 cpc_aux_rd32(u64 base, u64 byte_off);
extern u64 cpc_aux_rd64(u64 base, u64 byte_off);
extern u64 cpc_cert_aux_off(u64 cert_ptr);
extern u64 cpc_node_lit_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_node_lit_bound(u64 in0_ptr, u64 cert_ptr, u32 nid);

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

u64 cpc_bv_read_monom(u64 work_ptr, u32 root_tid, u64 vmap_ptr,
                      u64 n_vars, u64 stk_ptr, u64 out_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 *stk = (u64 *)stk_ptr;
  u64 *out = (u64 *)out_ptr;
  u64 coeff = 1ULL;
  u64 m0 = 0ULL;
  u64 m1 = 0ULL;
  stk[0] = (u64)root_tid;
  u64 sp = 1ULL;
  u64 budget = ((u64)st->total_nodes << 2ULL) + 64ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u32 tid = (u32)stk[sp];
    u32 matched = 0u;
    u64 v = 0ULL;
    while (v < n_vars) {
      if (cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL) == (u64)tid) {
        if (v < 8ULL) {
          m0 = m0 + (1ULL << (v << 3ULL));
        } else {
          m1 = m1 + (1ULL << ((v - 8ULL) << 3ULL));
        }
        if (((m0 | m1) & 0x8080808080808080ULL) != 0ULL) {
          return 0ULL;
        }
        matched = 1u;
        v = n_vars;
      } else {
        v = v + 1ULL;
      }
    }
    if (matched == 0u) {
      const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
      u32 op = nr->op_ar & 0xFFFFu;
      u32 ar = nr->op_ar >> 16u;
      if (ar == CPC_AR_LITERAL && op == CPC_OP_BV_LIT) {
        u32 n_lit = cpc_node_lit_bound(in0_ptr, cert_ptr, tid);
        if (nr->a1 == 0u) {
          coeff = 0ULL;
        } else if (nr->a0 < n_lit) {
          u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, tid);
          coeff = coeff * cpc_rd_u64(lit_base, (u64)nr->a0);
        } else {
          return 0ULL;
        }
      } else if (ar == CPC_AR_INLINE1 && op == CPC_OP_BV_NEG) {
        if (sp >= 32ULL) { return 0ULL; }
        coeff = coeff * 0xFFFFFFFFFFFFFFFFULL;
        stk[sp] = (u64)nr->a0;
        sp = sp + 1ULL;
      } else if (ar == CPC_AR_INLINE2 && op == CPC_OP_BV_MUL) {
        if (sp + 2ULL > 32ULL) { return 0ULL; }
        stk[sp] = (u64)nr->a0;
        stk[sp + 1ULL] = (u64)nr->a1;
        sp = sp + 2ULL;
      } else {
        return 0ULL;
      }
    }
  }
  if (sp != 0ULL) {
    return 0ULL;
  }
  out[0] = coeff;
  out[1] = m0;
  out[2] = m1;
  return 1ULL;
}

u64 cpc_bv_accum_expr(u64 work_ptr, u32 root_tid, u64 sign,
                      u64 vmap_ptr, u64 nv_and_cap, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_cap & 0xFFFFFFFFULL;
  u64 cap = nv_and_cap >> 32ULL;
  u64 *stk = (u64 *)scratch_ptr;
  u64 stk_mul = scratch_ptr + 512ULL;
  u64 *tmp_m = (u64 *)(scratch_ptr + 768ULL);
  u64 *tmp_m2 = (u64 *)(scratch_ptr + 800ULL);
  u64 *soa = (u64 *)(scratch_ptr + 1024ULL);
  u64 acc_len = tmp_m[3];
  stk[0] = (u64)root_tid | ((u64)CPC_NONE_ID << 32ULL);
  stk[1] = sign;
  u64 sp = 1ULL;
  u64 budget = ((u64)st->total_nodes << 4ULL) + (cap << 2ULL) + 256ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u64 packed = stk[sp << 1ULL];
    u32 tid1 = (u32)(packed & 0xFFFFFFFFULL);
    u32 tid2 = (u32)(packed >> 32ULL);
    u64 sc = stk[(sp << 1ULL) + 1ULL];
    u32 is_var1 = 0u;
    u64 v = 0ULL;
    while (v < n_vars) {
      if (cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL) == (u64)tid1) {
        is_var1 = 1u;
        v = n_vars;
      } else {
        v = v + 1ULL;
      }
    }
    const CpcNodeRec *nr1 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid1);
    u32 op1 = nr1->op_ar & 0xFFFFu;
    u32 ar1 = nr1->op_ar >> 16u;
    if (is_var1 == 0u && ar1 == CPC_AR_INLINE2 && op1 == CPC_OP_BV_ADD) {
      if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      u64 hi2 = (u64)tid2 << 32ULL;
      stk[sp << 1ULL] = (u64)nr1->a0 | hi2;
      stk[(sp << 1ULL) + 1ULL] = sc;
      stk[(sp + 1ULL) << 1ULL] = (u64)nr1->a1 | hi2;
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = sc;
      sp = sp + 2ULL;
    } else if (is_var1 == 0u && ar1 == CPC_AR_INLINE2 && op1 == CPC_OP_BV_SUB) {
      if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      u64 hi2 = (u64)tid2 << 32ULL;
      stk[sp << 1ULL] = (u64)nr1->a0 | hi2;
      stk[(sp << 1ULL) + 1ULL] = sc;
      stk[(sp + 1ULL) << 1ULL] = (u64)nr1->a1 | hi2;
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
      sp = sp + 2ULL;
    } else if (is_var1 == 0u && ar1 == CPC_AR_INLINE1 && op1 == CPC_OP_BV_NEG) {
      if (sp >= 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      u64 hi2 = (u64)tid2 << 32ULL;
      stk[sp << 1ULL] = (u64)nr1->a0 | hi2;
      stk[(sp << 1ULL) + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
      sp = sp + 1ULL;
    } else if (tid2 == CPC_NONE_ID) {
      if (is_var1 == 0u && ar1 == CPC_AR_INLINE2 && op1 == CPC_OP_BV_MUL) {
        if (sp >= 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
        stk[sp << 1ULL] = (u64)nr1->a0 | ((u64)nr1->a1 << 32ULL);
        stk[(sp << 1ULL) + 1ULL] = sc;
        sp = sp + 1ULL;
      } else {
        if (acc_len >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
        if (cpc_bv_read_monom(work_ptr, tid1, vmap_ptr, n_vars, stk_mul,
                              scratch_ptr + 768ULL) == 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
        soa[acc_len] = sc * tmp_m[0];
        soa[cap + acc_len] = tmp_m[1];
        soa[(cap << 1ULL) + acc_len] = tmp_m[2];
        acc_len = acc_len + 1ULL;
      }
    } else {
      u32 is_var2 = 0u;
      u64 v2 = 0ULL;
      while (v2 < n_vars) {
        if (cpc_aux_rd32(vmap_ptr, (1ULL + v2) << 2ULL) == (u64)tid2) {
          is_var2 = 1u;
          v2 = n_vars;
        } else {
          v2 = v2 + 1ULL;
        }
      }
      const CpcNodeRec *nr2 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid2);
      u32 op2 = nr2->op_ar & 0xFFFFu;
      u32 ar2 = nr2->op_ar >> 16u;
      if (is_var2 == 0u && ar2 == CPC_AR_INLINE2 && op2 == CPC_OP_BV_ADD) {
        if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
        u64 lo1 = (u64)tid1;
        stk[sp << 1ULL] = lo1 | ((u64)nr2->a0 << 32ULL);
        stk[(sp << 1ULL) + 1ULL] = sc;
        stk[(sp + 1ULL) << 1ULL] = lo1 | ((u64)nr2->a1 << 32ULL);
        stk[((sp + 1ULL) << 1ULL) + 1ULL] = sc;
        sp = sp + 2ULL;
      } else if (is_var2 == 0u && ar2 == CPC_AR_INLINE2 && op2 == CPC_OP_BV_SUB) {
        if (sp + 2ULL > 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
        u64 lo1 = (u64)tid1;
        stk[sp << 1ULL] = lo1 | ((u64)nr2->a0 << 32ULL);
        stk[(sp << 1ULL) + 1ULL] = sc;
        stk[(sp + 1ULL) << 1ULL] = lo1 | ((u64)nr2->a1 << 32ULL);
        stk[((sp + 1ULL) << 1ULL) + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
        sp = sp + 2ULL;
      } else if (is_var2 == 0u && ar2 == CPC_AR_INLINE1 && op2 == CPC_OP_BV_NEG) {
        if (sp >= 32ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
        stk[sp << 1ULL] = (u64)tid1 | ((u64)nr2->a0 << 32ULL);
        stk[(sp << 1ULL) + 1ULL] = sc * 0xFFFFFFFFFFFFFFFFULL;
        sp = sp + 1ULL;
      } else {
        if (acc_len >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
        if (cpc_bv_read_monom(work_ptr, tid1, vmap_ptr, n_vars, stk_mul,
                              scratch_ptr + 800ULL) == 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
        if (cpc_bv_read_monom(work_ptr, tid2, vmap_ptr, n_vars, stk_mul,
                              scratch_ptr + 768ULL) == 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
        u64 m0 = tmp_m2[1] + tmp_m[1];
        u64 m1 = tmp_m2[2] + tmp_m[2];
        if (((m0 | m1) & 0x8080808080808080ULL) != 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
        soa[acc_len] = (sc * tmp_m2[0]) * tmp_m[0];
        soa[cap + acc_len] = m0;
        soa[(cap << 1ULL) + acc_len] = m1;
        acc_len = acc_len + 1ULL;
      }
    }
  }
  if (sp != 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  tmp_m[3] = acc_len;
  return acc_len;
}

u64 cpc_bv_neg_poly_acc(u64 poly_ptr, u64 soa_ptr, u64 cap, u64 acc_len) {
  u64 nt = cpc_aux_rd64(poly_ptr, 0ULL);
  if (nt > cap || nt > cap - acc_len) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 *soa = (u64 *)soa_ptr;
  u64 j = 0ULL;
  while (j < nt) {
    u64 c = cpc_aux_rd64(poly_ptr, (1ULL + 3ULL * j) << 3ULL);
    u64 m0 = cpc_aux_rd64(poly_ptr, (2ULL + 3ULL * j) << 3ULL);
    u64 m1 = cpc_aux_rd64(poly_ptr, (3ULL + 3ULL * j) << 3ULL);
    soa[acc_len] = 0ULL - c;
    soa[cap + acc_len] = m0;
    soa[(cap << 1ULL) + acc_len] = m1;
    acc_len = acc_len + 1ULL;
    j = j + 1ULL;
  }
  return acc_len;
}

u64 cpc_bv_check_poly_match(u64 work_ptr, u32 tid, u64 vmap_ptr,
                            u64 nv_and_w, u64 poly_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (sub_wlen < 1088ULL) { return 0ULL; }
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  u64 scr = work_ptr + st->scratch_off;
  u64 cap = (sub_wlen - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = cpc_bv_accum_expr(work_ptr, tid, 1ULL, vmap_ptr,
                              n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = cpc_bv_neg_poly_acc(poly_ptr, scr + 1024ULL, cap, acc);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 cpc_bv_check_diff_eq(u64 work_ptr, u64 t1_t2, u64 vmap_ptr,
                         u64 nv_and_w, u64 poly_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (sub_wlen < 1088ULL) { return 0ULL; }
  u32 t1 = (u32)t1_t2;
  u32 t2 = (u32)(t1_t2 >> 32ULL);
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  u64 scr = work_ptr + st->scratch_off;
  u64 cap = (sub_wlen - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = cpc_bv_accum_expr(work_ptr, t1, 1ULL, vmap_ptr,
                              n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = cpc_bv_accum_expr(work_ptr, t2, 0xFFFFFFFFFFFFFFFFULL, vmap_ptr,
                          n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  acc = cpc_bv_neg_poly_acc(poly_ptr, scr + 1024ULL, cap, acc);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 cpc_bv_lit_matches_hyp(u64 work_ptr, u32 tid, u32 is_neg_in_concl,
                           u64 vmap_ptr, u64 nv_and_w, u64 poly_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u32 eq_tid = tid;
  u32 want_op = CPC_OP_EQ;
  if (is_neg_in_concl == 1u) {
    u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, tid);
    if (inner != CPC_NONE_ID) {
      eq_tid = inner;
    } else {
      want_op = CPC_OP_DISTINCT;
    }
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
  if (nr->op_ar != (want_op | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  u32 t1 = nr->a0;
  u32 t2 = nr->a1;
  u64 want_sp = (CPC_SPACK_BV_TAG << 32ULL) | width;
  if (cpc_node_spack(in0_ptr, cert_ptr, t1) != want_sp) {
    return 0ULL;
  }
  if (cpc_bv_check_diff_eq(work_ptr, (u64)t1 | ((u64)t2 << 32ULL),
                           vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
    return 1ULL;
  }
  return cpc_bv_check_diff_eq(work_ptr, (u64)t2 | ((u64)t1 << 32ULL),
                              vmap_ptr, nv_and_w, poly_ptr);
}

u64 cpc_bv_justify_hyp(u64 work_ptr, u64 step_ptr, u64 vmap_ptr, u64 nv_and_w, u64 poly_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      if (cpc_bv_lit_matches_hyp(work_ptr, ftid, 0u, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_bv_lit_matches_hyp(work_ptr, cur, 1u, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_bv_lit_matches_hyp(work_ptr, nr->a0, 1u, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_bv_lit_matches_hyp(work_ptr, lk, 1u, vmap_ptr, nv_and_w, poly_ptr) == 1ULL) {
          return 1ULL;
        }
        k = k + 1u;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 cpc_bv_check_sop(u64 work_ptr, u32 tid, u64 vmap_ptr,
                     u64 nv_and_w, u64 bp_ptr, u64 pos_and_cnt) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (sub_wlen < 1088ULL) { return 0ULL; }
  u64 start_w = pos_and_cnt & 0xFFFFFFFFULL;
  u64 count = pos_and_cnt >> 32ULL;
  u64 n_vars = nv_and_w & 0xFFULL;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u64 mask = bvpoly_width_mask(width);
  if (mask == 0ULL) { return 0ULL; }
  if (count == 1ULL) {
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(st->in0_ptr, st->cert_ptr, tid);
    if (nr->op_ar == (CPC_OP_BV_MUL | (CPC_AR_INLINE2 << 16u))) {
      u64 n1 = cpc_aux_rd64(bp_ptr, start_w << 3ULL);
      u64 p2_w = start_w + 1ULL + 3ULL * n1;
      if (cpc_bv_check_poly_match(work_ptr, nr->a0, vmap_ptr, nv_and_w,
                                  bp_ptr + (start_w << 3ULL)) == 1ULL &&
          cpc_bv_check_poly_match(work_ptr, nr->a1, vmap_ptr, nv_and_w,
                                  bp_ptr + (p2_w << 3ULL)) == 1ULL) {
        return 1ULL;
      }
    }
  }
  u64 scr = work_ptr + st->scratch_off;
  u64 cap = (sub_wlen - 1024ULL) >> 6ULL;
  if (cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  u64 *tmp_m = (u64 *)(scr + 768ULL);
  tmp_m[3] = 0ULL;
  u64 acc = cpc_bv_accum_expr(work_ptr, tid, 1ULL, vmap_ptr,
                              n_vars | (cap << 32ULL), scr);
  if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 *soa = (u64 *)(scr + 1024ULL);
  const u64 *bp = (const u64 *)bp_ptr;
  u64 pos = start_w;
  u64 j = 0ULL;
  while (j < count) {
    u64 n1 = cpc_aux_rd64(bp_ptr, pos << 3ULL);
    u64 p2 = pos + 1ULL + 3ULL * n1;
    u64 n2 = cpc_aux_rd64(bp_ptr, p2 << 3ULL);
    acc = bvpoly_mul_acc(bp + pos, bp + p2, soa, cap, acc, 0xFFFFFFFFFFFFFFFFULL);
    if (acc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    pos = p2 + 1ULL + 3ULL * n2;
    j = j + 1ULL;
  }
  bvpoly_sort(soa, cap, acc);
  return bvpoly_check_zero(soa, cap, acc, mask);
}

u64 cpc_bv_match_goal_lit(u64 work_ptr, u32 tid, u32 is_prem_neg,
                          u64 vmap_ptr, u64 nv_and_w, u64 bp_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 width = (nv_and_w >> 8ULL) & 0xFFULL;
  u32 eq_tid = tid;
  u32 want_op = CPC_OP_EQ;
  if (is_prem_neg == 1u) {
    u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, tid);
    if (inner != CPC_NONE_ID) {
      eq_tid = inner;
    } else {
      want_op = CPC_OP_DISTINCT;
    }
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
  if (nr->op_ar != (want_op | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  u32 lhs = nr->a0;
  u32 rhs = nr->a1;
  u64 want_sp = (CPC_SPACK_BV_TAG << 32ULL) | width;
  if (cpc_node_spack(in0_ptr, cert_ptr, lhs) != want_sp) {
    return 0ULL;
  }
  u64 n_lhs = cpc_aux_rd64(bp_ptr, 24ULL);
  u64 n_rhs = cpc_aux_rd64(bp_ptr, 32ULL);
  u64 pos = 6ULL;
  u64 j = 0ULL;
  while (j < n_lhs) {
    u64 n1 = cpc_aux_rd64(bp_ptr, pos << 3ULL);
    pos = pos + 1ULL + 3ULL * n1;
    u64 n2 = cpc_aux_rd64(bp_ptr, pos << 3ULL);
    pos = pos + 1ULL + 3ULL * n2;
    j = j + 1ULL;
  }
  u64 rhs_start = pos;
  if (cpc_bv_check_sop(work_ptr, lhs, vmap_ptr, nv_and_w, bp_ptr,
                       6ULL | (n_lhs << 32ULL)) == 1ULL &&
      cpc_bv_check_sop(work_ptr, rhs, vmap_ptr, nv_and_w, bp_ptr,
                       rhs_start | (n_rhs << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  if (cpc_bv_check_sop(work_ptr, rhs, vmap_ptr, nv_and_w, bp_ptr,
                       6ULL | (n_lhs << 32ULL)) == 1ULL &&
      cpc_bv_check_sop(work_ptr, lhs, vmap_ptr, nv_and_w, bp_ptr,
                       rhs_start | (n_rhs << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_bv_justify_goal(u64 work_ptr, u64 step_ptr, u64 vmap_ptr, u64 nv_and_w, u64 bp_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      if (cpc_bv_match_goal_lit(work_ptr, ftid, 1u, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_bv_match_goal_lit(work_ptr, cur, 0u, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_bv_match_goal_lit(work_ptr, nr->a0, 0u, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_bv_match_goal_lit(work_ptr, lk, 0u, vmap_ptr, nv_and_w, bp_ptr) == 1ULL) {
          return 1ULL;
        }
        k = k + 1u;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 cpc_check_sub_bvp(u64 work_ptr, u64 step_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_BVP || flags != 0u || na != 4u) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 bp_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 bp_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 bc_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 bc_len = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((bp_off & 7ULL) != 0ULL || (bc_off & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (bp_off > aux_bytes || bp_len > aux_bytes - bp_off) { return 0ULL; }
  if (bc_off > aux_bytes || bc_len > aux_bytes - bc_off) { return 0ULL; }
  if ((bp_len & 7ULL) != 0ULL || (bc_len & 7ULL) != 0ULL || bp_len < 48ULL) { return 0ULL; }
  if (!(bp_off + bp_len <= bc_off || bc_off + bc_len <= bp_off)) { return 0ULL; }
  u64 bp_ptr = aux_base + bp_off;
  u64 bc_ptr = aux_base + bc_off;
  if (cpc_aux_rd64(bp_ptr, 0ULL) != (u64)CPC_BVP1_MAGIC) {
    return 0ULL;
  }
  u64 width = cpc_aux_rd64(bp_ptr, 8ULL);
  if (bvpoly_width_mask(width) == 0ULL) {
    return 0ULL;
  }
  u64 mode = cpc_aux_rd64(bp_ptr, 16ULL);
  u64 n_lhs = cpc_aux_rd64(bp_ptr, 24ULL);
  u64 n_rhs = cpc_aux_rd64(bp_ptr, 32ULL);
  u64 n_hyps = cpc_aux_rd64(bp_ptr, 40ULL);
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
  u64 vmap_off = (end_ab + 7ULL) & ~7ULL;
  if (vmap_off > aux_bytes || 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 vmap_ptr = aux_base + vmap_off;
  u64 n_vars = cpc_aux_rd32(vmap_ptr, 0ULL);
  if (n_vars > 16ULL || ((1ULL + n_vars) << 2ULL) > aux_bytes - vmap_off) { return 0ULL; }
  u64 want_sp = (CPC_SPACK_BV_TAG << 32ULL) | width;
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 vtid = cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL);
    if (vtid >= (u64)st->total_nodes) { return 0ULL; }
    if (cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid) != want_sp) { return 0ULL; }
    v = v + 1ULL;
  }
  u64 nv_and_w = n_vars | (width << 8ULL);
  pos = hyps_start;
  i = 0ULL;
  while (i < n_hyps) {
    if (cpc_bv_justify_hyp(work_ptr, step_ptr, vmap_ptr, nv_and_w,
                           bp_ptr + (pos << 3ULL)) == 0ULL) {
      return 0ULL;
    }
    pos = bvpoly_poly_end(bp, pwords, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    i = i + 1ULL;
  }
  if (mode == 0ULL) {
    if (cpc_bv_justify_goal(work_ptr, step_ptr, vmap_ptr, nv_and_w, bp_ptr) == 0ULL) {
      return 0ULL;
    }
  }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  return bvpoly_check_bytes((const u8 *)bp_ptr, bp_len, (const u8 *)bc_ptr, bc_len,
                            (u8 *)(work_ptr + st->scratch_off), sub_wlen);
}

u64 cpc_lrat_is_ws(u64 b) {
  if (b == 32ULL || (b >= 9ULL && b <= 13ULL)) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_lrat_skip_ws_comments(u64 ptr, u64 end) {
  u64 in_c = 0ULL;
  while (ptr < end) {
    u64 b = (u64)cpc_rd_u8(ptr, 0ULL);
    if (in_c == 1ULL) {
      ptr = ptr + 1ULL;
      if (b == 10ULL) { in_c = 0ULL; }
    } else if (cpc_lrat_is_ws(b) == 1ULL) {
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

u64 cpc_lrat_parse_nat(u64 ptr, u64 end, u64 out_ptr) {
  if (ptr >= end) { return 0ULL; }
  u64 b = (u64)cpc_rd_u8(ptr, 0ULL);
  if (b < 48ULL || b > 57ULL) { return 0ULL; }
  u64 acc = b - 48ULL;
  ptr = ptr + 1ULL;
  while (ptr < end) {
    b = (u64)cpc_rd_u8(ptr, 0ULL);
    if (b >= 48ULL && b <= 57ULL) {
      acc = acc * 10ULL + (b - 48ULL);
      if (acc >= 0x10000000ULL) { return 0ULL; }
      ptr = ptr + 1ULL;
    } else if (cpc_lrat_is_ws(b) == 1ULL) {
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

u64 cpc_lrat_parse_clause(u64 ptr, u64 end, u64 mv, u64 cl_buf, u64 cl_cap, u64 out_ptr) {
  u64 *cl = (u64 *)cl_buf;
  u64 *out = (u64 *)out_ptr;
  u64 n = 0ULL;
  while (ptr < end) {
    ptr = cpc_lrat_skip_ws_comments(ptr, end);
    if (ptr >= end) { return 0ULL; }
    u64 b = (u64)cpc_rd_u8(ptr, 0ULL);
    u64 is_neg = 0ULL;
    if (b == 45ULL) {
      is_neg = 1ULL;
      ptr = ptr + 1ULL;
    }
    if (cpc_lrat_parse_nat(ptr, end, out_ptr) == 0ULL) { return 0ULL; }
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

u64 cpc_lrat_lit_in_clause(u64 work_ptr, u64 lm_ptr, u64 n_lits, u64 cl_info, u32 tid) {
  const CpcState *st = (const CpcState *)work_ptr;
  const u64 *info = (const u64 *)cl_info;
  const u64 *cl = (const u64 *)info[0];
  u64 n_cl = info[1];
  u32 inner = cpc_unwrap_not(st->in0_ptr, st->cert_ptr, tid);
  u64 i = 0ULL;
  while (i < n_cl) {
    u64 code = cl[i];
    u64 v = code >> 1ULL;
    u64 is_neg = code & 1ULL;
    u64 j = 0ULL;
    while (j < n_lits) {
      if (cpc_aux_rd32(lm_ptr, j << 3ULL) == v) {
        u32 m_tid = (u32)cpc_aux_rd32(lm_ptr, (j << 3ULL) + 4ULL);
        if (is_neg == 0ULL && m_tid == tid) { return 1ULL; }
        if (is_neg == 1ULL && inner != CPC_NONE_ID && m_tid == inner) { return 1ULL; }
        j = n_lits;
      } else {
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  return 0ULL;
}

u64 cpc_lrat_formula_entails_cl(u64 work_ptr, u64 lm_ptr, u64 n_lits_and_info, u32 tid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const u64 *pair = (const u64 *)n_lits_and_info;
  u64 n_lits = pair[2];
  if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, tid) == 1ULL) {
    return 1ULL;
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (op == CPC_OP_OR) {
    if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 dk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, dk) == 0ULL) {
          return 0ULL;
        }
        k = k + 1u;
      }
      return 1ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      u32 cur = tid;
      u64 budget = (u64)st->total_nodes + 1ULL;
      while (budget > 0ULL) {
        budget = budget - 1ULL;
        if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, cur) == 1ULL) {
          return 1ULL;
        }
        const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
        if (cnr->op_ar == (CPC_OP_OR | (CPC_AR_INLINE2 << 16u))) {
          if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, cnr->a0) == 0ULL) {
            return 0ULL;
          }
          cur = cnr->a1;
        } else {
          return 0ULL;
        }
      }
      return 0ULL;
    }
  }
  if (op == CPC_OP_AND) {
    if (ar == CPC_AR_INLINE2) {
      if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, nr->a0) == 1ULL) {
        return 1ULL;
      }
      return cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, nr->a1);
    }
    if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 ck = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_lrat_lit_in_clause(work_ptr, lm_ptr, n_lits, n_lits_and_info, ck) == 1ULL) {
          return 1ULL;
        }
        k = k + 1u;
      }
    }
  }
  return 0ULL;
}

u64 cpc_check_sub_lrat(u64 work_ptr, u64 step_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 np = sh->n_prem;
  if (sh->opc_flags != CPC_STEP_SUB_LRAT || sh->n_arg != 6u) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 lm_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 n_lits = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 dim_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 dim_len = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  u64 lrat_off = (u64)cpc_rd_u32(step_ptr, aidx + 4ULL);
  u64 lrat_len = (u64)cpc_rd_u32(step_ptr, aidx + 5ULL);
  if (n_lits > CPC_MAX_SUB_COUNT || lm_off > aux_bytes || (n_lits << 3ULL) > aux_bytes - lm_off) {
    return 0ULL;
  }
  if (dim_off > aux_bytes || dim_len > aux_bytes - dim_off) { return 0ULL; }
  if (lrat_off > aux_bytes || lrat_len > aux_bytes - lrat_off) { return 0ULL; }
  if (!(dim_off + dim_len <= lrat_off || lrat_off + lrat_len <= dim_off)) { return 0ULL; }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (sub_wlen < 256ULL) { return 0ULL; }
  u64 dim_ptr = aux_base + dim_off;
  u64 dim_end = dim_ptr + dim_len;
  u64 scr = work_ptr + st->scratch_off;
  if (lb_parse_dimacs_header(dim_ptr, dim_end, scr) == 0ULL) {
    return 0ULL;
  }
  const u64 *hdr = (const u64 *)scr;
  u64 mv = hdr[0];
  u64 nc = hdr[1];
  u64 cur_ptr = hdr[9];
  u64 tot_nodes = (u64)st->total_nodes;
  u64 v2t_bytes = ((mv + 2ULL) >> 1ULL) << 3ULL;
  u64 mark_bytes = tot_nodes << 3ULL;
  if (v2t_bytes > sub_wlen - 128ULL) { return 0ULL; }
  if (mark_bytes >= (sub_wlen - 128ULL) - v2t_bytes) { return 0ULL; }
  u32 *var_to_tid = (u32 *)(scr + 128ULL);
  u64 *mark = (u64 *)(scr + 128ULL + v2t_bytes);
  u64 cl_buf = scr + 128ULL + v2t_bytes + mark_bytes;
  u64 cl_cap = ((sub_wlen - 128ULL) - v2t_bytes - mark_bytes) >> 3ULL;
  u64 vk = 0ULL;
  while (vk <= mv) {
    var_to_tid[vk] = CPC_NONE_ID;
    vk = vk + 1ULL;
  }
  u64 lm_ptr = aux_base + lm_off;
  u64 i = 0ULL;
  while (i < n_lits) {
    u64 v = cpc_aux_rd32(lm_ptr, i << 3ULL);
    u64 tid = cpc_aux_rd32(lm_ptr, (i << 3ULL) + 4ULL);
    if (v < 1ULL || v > mv || tid >= tot_nodes) { return 0ULL; }
    if (cpc_node_spack(in0_ptr, cert_ptr, (u32)tid) != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    if (var_to_tid[v] != CPC_NONE_ID) { return 0ULL; }
    var_to_tid[v] = (u32)tid;
    i = i + 1ULL;
  }
  u64 mk = 0ULL;
  while (mk < tot_nodes) {
    mark[mk] = 0ULL;
    mk = mk + 1ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 prob_n_nodes = (u64)ph->n_nodes;
  u64 prob_node_base = in0_ptr + CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)ph->n_syms) << 4ULL);
  u64 cert_node_base = cert_ptr + CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x) << 4ULL);
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u64 *cl = (u64 *)cl_buf;
  u64 ci = 0ULL;
  while (ci < nc) {
    if (cpc_lrat_parse_clause(cur_ptr, dim_end, mv, cl_buf, cl_cap, scr + 80ULL) == 0ULL) {
      return 0ULL;
    }
    const u64 *out = (const u64 *)(scr + 80ULL);
    u64 n_cl = out[0];
    cur_ptr = out[1];
    u64 stamp = ci + 1ULL;
    u64 j = 0ULL;
    while (j < n_cl) {
      u64 code = cl[j];
      u64 v = code >> 1ULL;
      u32 mtid = var_to_tid[v];
      if (mtid != CPC_NONE_ID) {
        u64 old_m = mark[mtid];
        if ((code & 1ULL) == 0ULL) {
          mark[mtid] = (old_m & 0xFFFFFFFF00000000ULL) | stamp;
        } else {
          mark[mtid] = (old_m & 0x00000000FFFFFFFFULL) | (stamp << 32ULL);
        }
      }
      j = j + 1ULL;
    }
    u32 entailed = 0u;
    u32 hint_p = (ci < (u64)np) ? (u32)ci : np;
    u32 try_idx = 0u;
    while (try_idx <= np && entailed == 0u) {
      u32 p = (try_idx == 0u) ? hint_p : (try_idx - 1u);
      if (p < np) {
        u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
        u32 ftid = fact_arr[pid];
        if ((u64)ftid < tot_nodes) {
          u32 mode = 0u;
          u32 fa0 = 0u;
          u32 fa1 = 0u;
          if ((mark[ftid] & 0xFFFFFFFFULL) == stamp) {
            entailed = 1u;
          } else {
            u64 faddr = ((u64)ftid < prob_n_nodes)
              ? (prob_node_base + ((u64)ftid << 4ULL))
              : (cert_node_base + (((u64)ftid - prob_n_nodes) << 4ULL));
            const CpcNodeRec *fnr = (const CpcNodeRec *)faddr;
            u32 fop_ar = fnr->op_ar;
            fa0 = fnr->a0;
            fa1 = fnr->a1;
            if (fop_ar == (CPC_OP_NOT | (CPC_AR_INLINE1 << 16u))) {
              if ((mark[fa0] >> 32ULL) == stamp) { entailed = 1u; }
            } else if (fop_ar == (CPC_OP_AND | (CPC_AR_INLINE2 << 16u))) {
              mode = 1u;
            } else if (fop_ar == (CPC_OP_AND | (CPC_AR_POOLED << 16u))) {
              mode = 2u;
            } else if (fop_ar == (CPC_OP_OR | (CPC_AR_POOLED << 16u))) {
              mode = 3u;
            } else if (fop_ar == (CPC_OP_OR | (CPC_AR_INLINE2 << 16u))) {
              mode = 4u;
            }
          }
          if (mode != 0u) {
            u64 pbase = ((u64)ftid < prob_n_nodes)
              ? (prob_node_base + (prob_n_nodes << 4ULL))
              : (cert_node_base + ((u64)ch->n_nodes_x << 4ULL));
            u32 n_ch = (mode == 1u) ? 2u : fa1;
            u32 cur = ftid;
            u32 k = 0u;
            u32 done = 0u;
            u64 budget = tot_nodes + (u64)fa1 + 2ULL;
            while (budget > 0ULL && done == 0u) {
              budget = budget - 1ULL;
              u32 chk = cur;
              u32 have_chk = 1u;
              u32 last_ch = 0u;
              if (mode == 4u) {
                if ((mark[cur] & 0xFFFFFFFFULL) == stamp) {
                  entailed = 1u;
                  done = 1u;
                  have_chk = 0u;
                } else {
                  u64 caddr = ((u64)cur < prob_n_nodes)
                    ? (prob_node_base + ((u64)cur << 4ULL))
                    : (cert_node_base + (((u64)cur - prob_n_nodes) << 4ULL));
                  const CpcNodeRec *cnr = (const CpcNodeRec *)caddr;
                  if (cnr->op_ar == (CPC_OP_OR | (CPC_AR_INLINE2 << 16u))) {
                    chk = cnr->a0;
                    cur = cnr->a1;
                  } else {
                    last_ch = 1u;
                  }
                }
              } else if (k >= n_ch) {
                have_chk = 0u;
                done = 1u;
                if (mode == 3u) { entailed = 1u; }
              } else {
                chk = (mode == 1u) ? ((k == 0u) ? fa0 : fa1)
                                   : cpc_rd_u32(pbase, (u64)fa0 + (u64)k);
                k = k + 1u;
              }
              if (have_chk == 1u) {
                u64 hit = 0ULL;
                if ((mark[chk] & 0xFFFFFFFFULL) == stamp) {
                  hit = 1ULL;
                } else {
                  u64 xaddr = ((u64)chk < prob_n_nodes)
                    ? (prob_node_base + ((u64)chk << 4ULL))
                    : (cert_node_base + (((u64)chk - prob_n_nodes) << 4ULL));
                  const CpcNodeRec *xnr = (const CpcNodeRec *)xaddr;
                  if (xnr->op_ar == (CPC_OP_NOT | (CPC_AR_INLINE1 << 16u))) {
                    if ((mark[xnr->a0] >> 32ULL) == stamp) { hit = 1ULL; }
                  }
                }
                if (mode <= 2u) {
                  if (hit == 1ULL) {
                    entailed = 1u;
                    done = 1u;
                  }
                } else if (hit == 0ULL) {
                  done = 1u;
                } else if (last_ch == 1u) {
                  entailed = 1u;
                  done = 1u;
                }
              }
            }
          }
        }
      }
      try_idx = try_idx + 1u;
    }
    if (entailed == 0u) { return 0ULL; }
    ci = ci + 1ULL;
  }
  if (cpc_lrat_skip_ws_comments(cur_ptr, dim_end) != dim_end) {
    return 0ULL;
  }
  u64 lr = lrat_check_bytes(dim_ptr, dim_len, aux_base + lrat_off, lrat_len, scr, sub_wlen);
  return (lr == 1ULL) ? 1ULL : 0ULL;
}
"

theorem cpcSubBvpLratFns_wf : ∀ f ∈ cpc_sub_bvp_lrat_fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
