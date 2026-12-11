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
# Shared CPC/Sundance Theory-of-Arrays Proof Rules (`Cpc.CheckCore.Src.RulesArray`)

Pure zero-exit, acyclic, read-only Extended C0 (`<= 6` arguments per function, `0` recursion,
`0` per-step typing rescans, `0` workspace scratch writes) implementation of `cpc_check_array`
and its 13 helpers over `CpcState` and combined `PROB ‖ CERT.NODEX` addressing (`cpc_node_addr`,
`cpc_node_pool_base`), verifying all four `CPC1` Theory-of-Arrays rules (`0x00B0..0x00B3`):

- `0x00B0` (`arraysReadOverWrite` / ROW2): `i ≠ j → select(store(a, i, v), j) = select(a, j)`
- `0x00B1` (`arraysReadOverWriteContra`): `select(store(a, i, v), j) ≠ select(a, j) → i = j`
- `0x00B2` (`arraysReadOverWrite1` / ROW1 + `constArray` collapse + array congruence):
  - `i = j → select(store(a, i, v), j) = v` (including unconditional `select(store(a, i, v), i)`),
  - `select(((as const (Array σ τ)) v), i) = v`,
  - `select`, `store`, and `constArray` equality congruence clauses.
- `0x00B3` (`arraysExt`): `a ≠ b → select(a, arrayDeqDiff(a, b)) ≠ select(b, arrayDeqDiff(a, b))`.

Every rule uniformly supports clausal `OR` (`INLINE2` and `POOLED`), top-level `IMPLIES(hyp, rhs)`,
and premise-discharged unit presentations via `cpc_arr_justify_eq` (reusing `cpc_justify_eq` and
`cpc_lit_justifies_eq` from `SubCcLfk`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk

public section

run_cmd elabProjectC0 (postlude := true) `cpc_rules_array "
#include \"cpc_rules_internal.h\"

extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_unwrap_not(u64 in0_ptr, u64 cert_ptr, u32 tid);
extern u64 cpc_lit_justifies_eq(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 t1, u32 t2, u32 is_diseq);
extern u64 cpc_justify_eq(u64 work_ptr, u64 step_ptr, u32 t1, u32 t2, u32 is_diseq);

u64 cpc_arr_or_has_lit(u64 in0_ptr, u64 cert_ptr, u32 cur, u32 t1, u32 t2, u32 is_diseq) {
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, cur, t1, t2, is_diseq) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, nr->a0, t1, t2, is_diseq) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, lk, t1, t2, is_diseq) == 1ULL) {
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

u64 cpc_arr_justify_eq(u64 work_ptr, u64 step_ptr, u32 t1, u32 t2, u32 is_diseq) {
  if (cpc_justify_eq(work_ptr, step_ptr, t1, t2, is_diseq) == 1ULL) {
    return 1ULL;
  }
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar != (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, cnr->a0, t1, t2, is_diseq) == 1ULL) {
    return 1ULL;
  }
  u32 want_in_concl = (is_diseq == 0u) ? 1u : 0u;
  return cpc_arr_or_has_lit(in0_ptr, cert_ptr, cnr->a1, t1, t2, want_in_concl);
}

u64 cpc_arr_eq_or_just(u64 work_ptr, u64 step_ptr, u32 t1, u32 t2) {
  if (t1 == t2) {
    return 1ULL;
  }
  return cpc_arr_justify_eq(work_ptr, step_ptr, t1, t2, 0u);
}

u32 cpc_arr_find_pos_eq(u64 in0_ptr, u64 cert_ptr, u32 concl) {
  u32 cur = concl;
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar == (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
    cur = cnr->a1;
  }
  u32 want_eq = CPC_OP_EQ | (CPC_AR_INLINE2 << 16u);
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    if (nr->op_ar == want_eq) {
      return cur;
    }
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return CPC_NONE_ID;
    }
    if (ar == CPC_AR_INLINE2) {
      u32 l0 = nr->a0;
      const CpcNodeRec *lnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, l0);
      if (lnr->op_ar == want_eq) {
        return l0;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        const CpcNodeRec *lnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, lk);
        if (lnr->op_ar == want_eq) {
          return lk;
        }
        k = k + 1u;
      }
      return CPC_NONE_ID;
    } else {
      return CPC_NONE_ID;
    }
  }
  return CPC_NONE_ID;
}

u64 cpc_arr_verify_row1_dir(u64 work_ptr, u64 step_ptr, u32 t1, u32 t2) {
  const CpcState *st = (const CpcState *)work_ptr;
  if (t1 >= st->total_nodes || t2 >= st->total_nodes) {
    return 0ULL;
  }
  if (cpc_arr_justify_eq(work_ptr, step_ptr, t1, t2, 1u) == 0ULL) {
    return 0ULL;
  }
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *r1 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t1);
  const CpcNodeRec *r2 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t2);
  u32 op_ar1 = r1->op_ar;
  u32 op_ar2 = r2->op_ar;
  u32 sid1 = r1->sort_id;
  u32 sid2 = r2->sort_id;
  u32 want_sel = CPC_OP_ARRAY_SELECT | (CPC_AR_INLINE2 << 16u);
  u32 want_st = CPC_OP_ARRAY_STORE | (CPC_AR_POOLED << 16u);
  u32 want_cst = CPC_OP_ARRAY_CONST | (CPC_AR_INLINE1 << 16u);
  if (op_ar1 == want_sel) {
    u32 arr1 = r1->a0;
    u32 idx1 = r1->a1;
    const CpcNodeRec *ar_rec = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, arr1);
    if (ar_rec->op_ar == want_st && ar_rec->a1 == 3u) {
      u64 spb = cpc_node_pool_base(in0_ptr, cert_ptr, arr1);
      u32 st_idx = cpc_rd_u32(spb, (u64)ar_rec->a0 + 1ULL);
      u32 st_val = cpc_rd_u32(spb, (u64)ar_rec->a0 + 2ULL);
      if (st_val == t2 && cpc_arr_eq_or_just(work_ptr, step_ptr, st_idx, idx1) == 1ULL) {
        return 1ULL;
      }
    }
    if (ar_rec->op_ar == want_cst) {
      if (ar_rec->a0 == t2) {
        return 1ULL;
      }
    }
    if (op_ar2 == want_sel && sid1 == sid2) {
      u32 arr2 = r2->a0;
      u32 idx2 = r2->a1;
      const CpcNodeRec *ar2_rec = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, arr2);
      if (ar_rec->sort_id == ar2_rec->sort_id &&
          cpc_arr_eq_or_just(work_ptr, step_ptr, arr1, arr2) == 1ULL &&
          cpc_arr_eq_or_just(work_ptr, step_ptr, idx1, idx2) == 1ULL) {
        return 1ULL;
      }
    }
  }
  if (op_ar1 == want_cst && op_ar2 == want_cst && sid1 == sid2) {
    return cpc_arr_eq_or_just(work_ptr, step_ptr, r1->a0, r2->a0);
  }
  if (op_ar1 == want_st && op_ar2 == want_st && sid1 == sid2) {
    if (r1->a1 == 3u && r2->a1 == 3u) {
      u64 pb1 = cpc_node_pool_base(in0_ptr, cert_ptr, t1);
      u64 pb2 = cpc_node_pool_base(in0_ptr, cert_ptr, t2);
      u32 b1 = cpc_rd_u32(pb1, (u64)r1->a0);
      u32 i1 = cpc_rd_u32(pb1, (u64)r1->a0 + 1ULL);
      u32 v1 = cpc_rd_u32(pb1, (u64)r1->a0 + 2ULL);
      u32 b2 = cpc_rd_u32(pb2, (u64)r2->a0);
      u32 i2 = cpc_rd_u32(pb2, (u64)r2->a0 + 1ULL);
      u32 v2 = cpc_rd_u32(pb2, (u64)r2->a0 + 2ULL);
      if (cpc_arr_eq_or_just(work_ptr, step_ptr, b1, b2) == 1ULL &&
          cpc_arr_eq_or_just(work_ptr, step_ptr, i1, i2) == 1ULL &&
          cpc_arr_eq_or_just(work_ptr, step_ptr, v1, v2) == 1ULL) {
        return 1ULL;
      }
    }
  }
  return 0ULL;
}

u64 cpc_arr_check_row1(u64 work_ptr, u64 step_ptr, u32 concl) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u32 eq_tid = cpc_arr_find_pos_eq(in0_ptr, cert_ptr, concl);
  if (eq_tid >= st->total_nodes) {
    return 0ULL;
  }
  const CpcNodeRec *enr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
  if (enr->op_ar != (CPC_OP_EQ | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  u32 lhs = enr->a0;
  u32 rhs = enr->a1;
  if (cpc_arr_verify_row1_dir(work_ptr, step_ptr, lhs, rhs) == 1ULL) {
    return 1ULL;
  }
  return cpc_arr_verify_row1_dir(work_ptr, step_ptr, rhs, lhs);
}

u64 cpc_arr_match_row2_dir(u64 in0_ptr, u64 cert_ptr, u32 w_tid, u32 r_tid) {
  const CpcNodeRec *wnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, w_tid);
  u32 want_sel = CPC_OP_ARRAY_SELECT | (CPC_AR_INLINE2 << 16u);
  if (wnr->op_ar != want_sel) {
    return 0ULL;
  }
  u32 store_tid = wnr->a0;
  u32 j_tid = wnr->a1;
  const CpcNodeRec *snr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, store_tid);
  if (snr->op_ar != (CPC_OP_ARRAY_STORE | (CPC_AR_POOLED << 16u)) || snr->a1 != 3u) {
    return 0ULL;
  }
  u64 spb = cpc_node_pool_base(in0_ptr, cert_ptr, store_tid);
  u32 base_a = cpc_rd_u32(spb, (u64)snr->a0);
  const CpcNodeRec *rnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, r_tid);
  if (rnr->op_ar != want_sel) {
    return 0ULL;
  }
  if (rnr->a0 == base_a && rnr->a1 == j_tid) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_arr_try_row2_lit(u64 in0_ptr, u64 cert_ptr, u32 lit_tid) {
  u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, lit_tid);
  u32 atom = (inner != CPC_NONE_ID) ? inner : lit_tid;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, atom);
  u32 want_eq = CPC_OP_EQ | (CPC_AR_INLINE2 << 16u);
  u32 want_dist = CPC_OP_DISTINCT | (CPC_AR_INLINE2 << 16u);
  if (nr->op_ar != want_eq && nr->op_ar != want_dist) {
    return CPC_BAD_NAT;
  }
  u32 x = nr->a0;
  u32 y = nr->a1;
  if (cpc_arr_match_row2_dir(in0_ptr, cert_ptr, x, y) == 1ULL) {
    return (u64)x | ((u64)y << 32ULL);
  }
  if (cpc_arr_match_row2_dir(in0_ptr, cert_ptr, y, x) == 1ULL) {
    return (u64)y | ((u64)x << 32ULL);
  }
  return CPC_BAD_NAT;
}

u64 cpc_arr_find_row2_cand(u64 work_ptr, u64 step_ptr, u32 concl) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 c0 = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, concl);
  if (c0 != CPC_BAD_NAT) {
    return c0;
  }
  u32 cur = concl;
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar == (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
    u64 h0 = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, cnr->a0);
    if (h0 != CPC_BAD_NAT) {
      return h0;
    }
    cur = cnr->a1;
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 ch = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, cur);
    if (ch != CPC_BAD_NAT) {
      return ch;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      budget = 0ULL;
    } else if (ar == CPC_AR_INLINE2) {
      u64 l0 = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, nr->a0);
      if (l0 != CPC_BAD_NAT) {
        return l0;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        u64 cl = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, lk);
        if (cl != CPC_BAD_NAT) {
          return cl;
        }
        k = k + 1u;
      }
      budget = 0ULL;
    } else {
      budget = 0ULL;
    }
  }
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      u64 cf = cpc_arr_try_row2_lit(in0_ptr, cert_ptr, ftid);
      if (cf != CPC_BAD_NAT) {
        return cf;
      }
    }
    p = p + 1u;
  }
  return CPC_BAD_NAT;
}

u64 cpc_arr_verify_row2(u64 work_ptr, u64 step_ptr, u32 sel_w, u32 sel_r) {
  const CpcState *st = (const CpcState *)work_ptr;
  if (sel_w >= st->total_nodes || sel_r >= st->total_nodes) {
    return 0ULL;
  }
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  if (cpc_arr_match_row2_dir(in0_ptr, cert_ptr, sel_w, sel_r) == 0ULL) {
    return 0ULL;
  }
  const CpcNodeRec *wnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, sel_w);
  u32 store_tid = wnr->a0;
  u32 j_tid = wnr->a1;
  const CpcNodeRec *snr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, store_tid);
  u64 spb = cpc_node_pool_base(in0_ptr, cert_ptr, store_tid);
  u32 i_tid = cpc_rd_u32(spb, (u64)snr->a0 + 1ULL);
  if (cpc_arr_justify_eq(work_ptr, step_ptr, i_tid, j_tid, 1u) == 0ULL) {
    return 0ULL;
  }
  return cpc_arr_justify_eq(work_ptr, step_ptr, sel_w, sel_r, 1u);
}

u64 cpc_arr_try_ext_lit(u64 in0_ptr, u64 cert_ptr, u32 lit_tid) {
  u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, lit_tid);
  u32 atom = (inner != CPC_NONE_ID) ? inner : lit_tid;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, atom);
  u32 want_op = (inner != CPC_NONE_ID) ? CPC_OP_EQ : CPC_OP_DISTINCT;
  if (nr->op_ar != (want_op | (CPC_AR_INLINE2 << 16u))) {
    return CPC_BAD_NAT;
  }
  u32 x = nr->a0;
  u32 y = nr->a1;
  const CpcNodeRec *xnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, x);
  const CpcNodeRec *ynr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, y);
  u32 want_sel = CPC_OP_ARRAY_SELECT | (CPC_AR_INLINE2 << 16u);
  if (xnr->op_ar != want_sel || ynr->op_ar != want_sel) {
    return CPC_BAD_NAT;
  }
  u32 ax = xnr->a0;
  u32 kx = xnr->a1;
  u32 ay = ynr->a0;
  u32 ky = ynr->a1;
  if (kx != ky) {
    return CPC_BAD_NAT;
  }
  const CpcNodeRec *knr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, kx);
  if (knr->op_ar != (CPC_OP_ARRAY_DEQ_DIFF | (CPC_AR_INLINE2 << 16u))) {
    return CPC_BAD_NAT;
  }
  u32 da = knr->a0;
  u32 db = knr->a1;
  if (ax == da && ay == db) {
    return (u64)x | ((u64)y << 32ULL);
  }
  if (ay == da && ax == db) {
    return (u64)y | ((u64)x << 32ULL);
  }
  return CPC_BAD_NAT;
}

u64 cpc_arr_find_ext_cand(u64 in0_ptr, u64 cert_ptr, u32 concl) {
  u32 cur = concl;
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar == (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
    cur = cnr->a1;
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 ch = cpc_arr_try_ext_lit(in0_ptr, cert_ptr, cur);
    if (ch != CPC_BAD_NAT) {
      return ch;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return CPC_BAD_NAT;
    }
    if (ar == CPC_AR_INLINE2) {
      u64 l0 = cpc_arr_try_ext_lit(in0_ptr, cert_ptr, nr->a0);
      if (l0 != CPC_BAD_NAT) {
        return l0;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        u64 cl = cpc_arr_try_ext_lit(in0_ptr, cert_ptr, lk);
        if (cl != CPC_BAD_NAT) {
          return cl;
        }
        k = k + 1u;
      }
      return CPC_BAD_NAT;
    } else {
      return CPC_BAD_NAT;
    }
  }
  return CPC_BAD_NAT;
}

u64 cpc_arr_verify_ext(u64 work_ptr, u64 step_ptr, u32 sa_tid, u32 sb_tid) {
  const CpcState *st = (const CpcState *)work_ptr;
  if (sa_tid >= st->total_nodes || sb_tid >= st->total_nodes) {
    return 0ULL;
  }
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, sa_tid);
  const CpcNodeRec *bnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, sb_tid);
  u32 want_sel = CPC_OP_ARRAY_SELECT | (CPC_AR_INLINE2 << 16u);
  if (anr->op_ar != want_sel || bnr->op_ar != want_sel) {
    return 0ULL;
  }
  u32 a_tid = anr->a0;
  u32 k_tid = anr->a1;
  u32 b_tid = bnr->a0;
  if (k_tid != bnr->a1) {
    return 0ULL;
  }
  const CpcNodeRec *knr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, k_tid);
  if (knr->op_ar != (CPC_OP_ARRAY_DEQ_DIFF | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  if (knr->a0 != a_tid || knr->a1 != b_tid) {
    return 0ULL;
  }
  if (cpc_arr_justify_eq(work_ptr, step_ptr, a_tid, b_tid, 1u) == 0ULL) {
    return 0ULL;
  }
  return cpc_arr_justify_eq(work_ptr, step_ptr, sa_tid, sb_tid, 0u);
}

u64 cpc_check_array(u64 work_ptr, u64 step_base, u64 pos) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_ptr = step_base + (pos << 2ULL);
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 concl = sh->concl;
  if (flags != 0u || opc < CPC_STEP_ARRAYS_ROW || opc > CPC_STEP_ARRAYS_EXT) {
    return 0ULL;
  }
  if (concl >= st->total_nodes) {
    return 0ULL;
  }
  if (opc == CPC_STEP_ARRAYS_ROW1) {
    return cpc_arr_check_row1(work_ptr, step_ptr, concl);
  }
  if (opc == CPC_STEP_ARRAYS_ROW || opc == CPC_STEP_ARRAYS_ROW_CONTRA) {
    u64 pair = cpc_arr_find_row2_cand(work_ptr, step_ptr, concl);
    if (pair == CPC_BAD_NAT) {
      return 0ULL;
    }
    return cpc_arr_verify_row2(work_ptr, step_ptr, (u32)pair, (u32)(pair >> 32ULL));
  }
  u64 epair = cpc_arr_find_ext_cand(in0_ptr, cert_ptr, concl);
  if (epair == CPC_BAD_NAT) {
    return 0ULL;
  }
  return cpc_arr_verify_ext(work_ptr, step_ptr, (u32)epair, (u32)(epair >> 32ULL));
}
"

theorem cpcRulesArrayFns_wf : ∀ f ∈ cpc_rules_array_fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
