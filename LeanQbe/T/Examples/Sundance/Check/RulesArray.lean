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
# Sundance Theory-of-Arrays Proof Rules (`Sundance/Check/RulesArray.lean`)

Zero-recursion, read-only Extended C0 implementation (`<= 6` arguments per function,
alignment-safe `sc_rd32` reads, strictly data-pure public interface) of `sc_check_array`
verifying all four `CPC1` Theory-of-Arrays rules (`0x00B0..0x00B3`):
- `0x00B0` (`arraysReadOverWrite` / ROW2): `i ≠ j → select(store(a, i, v), j) = select(a, j)`
- `0x00B1` (`arraysReadOverWriteContra`): `select(store(a, i, v), j) ≠ select(a, j) → i = j`
- `0x00B2` (`arraysReadOverWrite1` / ROW1 + `constArray` collapse + array congruence):
  - `i = j → select(store(a, i, v), j) = v` (including unconditional `select(store(a,i,v), i) = v`),
  - `select(((as const (Array σ τ)) v), i) = v`,
  - `select`, `store`, and `constArray` equality congruence clauses.
- `0x00B3` (`arraysExt`): `a ≠ b → select(a, arrayDeqDiff(a, b)) ≠ select(b, arrayDeqDiff(a, b))`.

Every rule supports clausal `OR` (`INLINE2` and `POOLED`), `IMPLIES`, and premise-discharged unit
presentations uniformly via `sc_arr_justify_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.RulesArray

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! rules_array "
#include \"sundance_check_internal.h\"

#define SC_STEP_ARRAYS_ROW        0x00B0ULL
#define SC_STEP_ARRAYS_ROW_CONTRA 0x00B1ULL
#define SC_STEP_ARRAYS_ROW1       0x00B2ULL
#define SC_STEP_ARRAYS_EXT        0x00B3ULL
#define SC_PAIR_NONE              0xFFFFFFFFFFFFFFFFULL

extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx);
extern u64 sc_check_prob_typed(u64 prob_ptr, u64 upto);

u64 sc_arr_unwrap_not(u64 prob_ptr, u64 node_off, u64 tid) {
  u64 rec = node_off + tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) == SC_OP_NOT && (w2 >> 16ULL) == SC_AR_INLINE1) {
    return sc_rd32(prob_ptr, rec);
  }
  return SC_NONE_ID;
}

u64 sc_arr_eq_matches(u64 prob_ptr, u64 node_off, u64 tid, u64 t1, u64 t2, u64 want_op) {
  u64 rec = node_off + tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) != want_op || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 a = sc_rd32(prob_ptr, rec);
  u64 b = sc_rd32(prob_ptr, rec + 4ULL);
  if ((a == t1 && b == t2) || (a == t2 && b == t1)) { return 1ULL; }
  return 0ULL;
}

u64 sc_arr_lit_justifies_eq(u64 prob_ptr, u64 node_off, u64 tid,
                            u64 t1, u64 t2, u64 is_diseq) {
  if (is_diseq == 0ULL) {
    return sc_arr_eq_matches(prob_ptr, node_off, tid, t1, t2, SC_OP_EQ);
  }
  if (sc_arr_eq_matches(prob_ptr, node_off, tid, t1, t2, SC_OP_DISTINCT) == 1ULL) {
    return 1ULL;
  }
  u64 inner = sc_arr_unwrap_not(prob_ptr, node_off, tid);
  if (inner == SC_NONE_ID) { return 0ULL; }
  return sc_arr_eq_matches(prob_ptr, node_off, inner, t1, t2, SC_OP_EQ);
}

u64 sc_arr_justify_eq(u64 state_ptr, u64 soff, u64 t1, u64 t2, u64 is_diseq) {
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
      if (sc_arr_lit_justifies_eq(prob_ptr, node_off, ftid, t1, t2, is_diseq) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1ULL;
  }
  u64 want_in_concl = (is_diseq == 0ULL) ? 1ULL : 0ULL;
  u64 cur = concl;
  u64 cw2 = sc_rd32(prob_ptr, node_off + concl * 16ULL + 8ULL);
  if ((cw2 & 0xFFFFULL) == SC_OP_IMPLIES && (cw2 >> 16ULL) == SC_AR_INLINE2) {
    u64 hyp = sc_rd32(prob_ptr, node_off + concl * 16ULL);
    if (sc_arr_lit_justifies_eq(prob_ptr, node_off, hyp, t1, t2, is_diseq) == 1ULL) {
      return 1ULL;
    }
    cur = sc_rd32(prob_ptr, node_off + concl * 16ULL + 4ULL);
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (sc_arr_lit_justifies_eq(prob_ptr, node_off, cur, t1, t2, want_in_concl) == 1ULL) {
      return 1ULL;
    }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      if (sc_arr_lit_justifies_eq(prob_ptr, node_off, l0, t1, t2, want_in_concl) == 1ULL) {
        return 1ULL;
      }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_arr_lit_justifies_eq(prob_ptr, node_off, lk, t1, t2, want_in_concl) == 1ULL) {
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

u64 sc_arr_eq_or_just(u64 state_ptr, u64 soff, u64 t1, u64 t2) {
  if (t1 == t2) { return 1ULL; }
  return sc_arr_justify_eq(state_ptr, soff, t1, t2, 0ULL);
}

u64 sc_arr_find_pos_eq(u64 prob_ptr, u64 node_off, u64 pool_off, u64 concl) {
  u64 cur = concl;
  u64 cw2 = sc_rd32(prob_ptr, node_off + concl * 16ULL + 8ULL);
  if ((cw2 & 0xFFFFULL) == SC_OP_IMPLIES && (cw2 >> 16ULL) == SC_AR_INLINE2) {
    cur = sc_rd32(prob_ptr, node_off + concl * 16ULL + 4ULL);
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    u64 op = w2 & 0xFFFFULL;
    u64 ar = w2 >> 16ULL;
    if (op == SC_OP_EQ && ar == SC_AR_INLINE2) { return cur; }
    if (op != SC_OP_OR) { return SC_NONE_ID; }
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      u64 lw2 = sc_rd32(prob_ptr, node_off + l0 * 16ULL + 8ULL);
      if ((lw2 & 0xFFFFULL) == SC_OP_EQ && (lw2 >> 16ULL) == SC_AR_INLINE2) { return l0; }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        u64 lw2 = sc_rd32(prob_ptr, node_off + lk * 16ULL + 8ULL);
        if ((lw2 & 0xFFFFULL) == SC_OP_EQ && (lw2 >> 16ULL) == SC_AR_INLINE2) { return lk; }
        k = k + 1ULL;
      }
      return SC_NONE_ID;
    } else {
      return SC_NONE_ID;
    }
  }
  return SC_NONE_ID;
}

u64 sc_arr_verify_row1_dir(u64 state_ptr, u64 soff, u64 t1, u64 t2) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  if (t1 >= st->n_prob_nodes || t2 >= st->n_prob_nodes) { return 0ULL; }
  if (sc_arr_justify_eq(state_ptr, soff, t1, t2, 1ULL) == 0ULL) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 r1 = node_off + t1 * 16ULL;
  u64 w1 = sc_rd32(prob_ptr, r1 + 8ULL);
  u64 op1 = w1 & 0xFFFFULL;
  u64 ar1 = w1 >> 16ULL;
  u64 sid1 = sc_rd32(prob_ptr, r1 + 12ULL);
  u64 r2 = node_off + t2 * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, r2 + 8ULL);
  u64 op2 = w2 & 0xFFFFULL;
  u64 ar2 = w2 >> 16ULL;
  u64 sid2 = sc_rd32(prob_ptr, r2 + 12ULL);
  if (op1 == SC_OP_ARRAY_SELECT && ar1 == SC_AR_INLINE2) {
    u64 arr1 = sc_rd32(prob_ptr, r1);
    u64 idx1 = sc_rd32(prob_ptr, r1 + 4ULL);
    u64 ar_rec = node_off + arr1 * 16ULL;
    u64 ar_w2 = sc_rd32(prob_ptr, ar_rec + 8ULL);
    u64 ar_op = ar_w2 & 0xFFFFULL;
    u64 ar_ar = ar_w2 >> 16ULL;
    if (ar_op == SC_OP_ARRAY_STORE && ar_ar == SC_AR_POOLED &&
        sc_rd32(prob_ptr, ar_rec + 4ULL) == 3ULL) {
      u64 spo = sc_rd32(prob_ptr, ar_rec);
      u64 st_idx = sc_rd32(prob_ptr, pool_off + (spo + 1ULL) * 4ULL);
      u64 st_val = sc_rd32(prob_ptr, pool_off + (spo + 2ULL) * 4ULL);
      if (st_val == t2 && sc_arr_eq_or_just(state_ptr, soff, st_idx, idx1) == 1ULL) {
        return 1ULL;
      }
    }
    if (ar_op == SC_OP_ARRAY_CONST && ar_ar == SC_AR_INLINE1) {
      u64 c_val = sc_rd32(prob_ptr, ar_rec);
      if (c_val == t2) { return 1ULL; }
    }
    if (op2 == SC_OP_ARRAY_SELECT && ar2 == SC_AR_INLINE2 && sid1 == sid2) {
      u64 arr2 = sc_rd32(prob_ptr, r2);
      u64 idx2 = sc_rd32(prob_ptr, r2 + 4ULL);
      u64 asid1 = sc_rd32(prob_ptr, node_off + arr1 * 16ULL + 12ULL);
      u64 asid2 = sc_rd32(prob_ptr, node_off + arr2 * 16ULL + 12ULL);
      if (asid1 == asid2 &&
          sc_arr_eq_or_just(state_ptr, soff, arr1, arr2) == 1ULL &&
          sc_arr_eq_or_just(state_ptr, soff, idx1, idx2) == 1ULL) {
        return 1ULL;
      }
    }
  }
  if (op1 == SC_OP_ARRAY_CONST && ar1 == SC_AR_INLINE1 &&
      op2 == SC_OP_ARRAY_CONST && ar2 == SC_AR_INLINE1 && sid1 == sid2) {
    u64 cv1 = sc_rd32(prob_ptr, r1);
    u64 cv2 = sc_rd32(prob_ptr, r2);
    return sc_arr_eq_or_just(state_ptr, soff, cv1, cv2);
  }
  if (op1 == SC_OP_ARRAY_STORE && ar1 == SC_AR_POOLED &&
      op2 == SC_OP_ARRAY_STORE && ar2 == SC_AR_POOLED && sid1 == sid2) {
    if (sc_rd32(prob_ptr, r1 + 4ULL) == 3ULL && sc_rd32(prob_ptr, r2 + 4ULL) == 3ULL) {
      u64 po1 = sc_rd32(prob_ptr, r1);
      u64 po2 = sc_rd32(prob_ptr, r2);
      u64 b1 = sc_rd32(prob_ptr, pool_off + po1 * 4ULL);
      u64 i1 = sc_rd32(prob_ptr, pool_off + (po1 + 1ULL) * 4ULL);
      u64 v1 = sc_rd32(prob_ptr, pool_off + (po1 + 2ULL) * 4ULL);
      u64 b2 = sc_rd32(prob_ptr, pool_off + po2 * 4ULL);
      u64 i2 = sc_rd32(prob_ptr, pool_off + (po2 + 1ULL) * 4ULL);
      u64 v2 = sc_rd32(prob_ptr, pool_off + (po2 + 2ULL) * 4ULL);
      if (sc_arr_eq_or_just(state_ptr, soff, b1, b2) == 1ULL &&
          sc_arr_eq_or_just(state_ptr, soff, i1, i2) == 1ULL &&
          sc_arr_eq_or_just(state_ptr, soff, v1, v2) == 1ULL) {
        return 1ULL;
      }
    }
  }
  return 0ULL;
}

u64 sc_arr_check_row1(u64 state_ptr, u64 soff, u64 concl) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 eq_tid = sc_arr_find_pos_eq(prob_ptr, node_off, pool_off, concl);
  if (eq_tid >= st->n_prob_nodes) { return 0ULL; }
  u64 erec = node_off + eq_tid * 16ULL;
  u64 ew2 = sc_rd32(prob_ptr, erec + 8ULL);
  if ((ew2 & 0xFFFFULL) != SC_OP_EQ || (ew2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 lhs = sc_rd32(prob_ptr, erec);
  u64 rhs = sc_rd32(prob_ptr, erec + 4ULL);
  if (sc_arr_verify_row1_dir(state_ptr, soff, lhs, rhs) == 1ULL) { return 1ULL; }
  return sc_arr_verify_row1_dir(state_ptr, soff, rhs, lhs);
}

u64 sc_arr_match_row2_dir(u64 prob_ptr, u64 node_off, u64 pool_off, u64 w_tid, u64 r_tid) {
  u64 wrec = node_off + w_tid * 16ULL;
  u64 ww2 = sc_rd32(prob_ptr, wrec + 8ULL);
  if ((ww2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (ww2 >> 16ULL) != SC_AR_INLINE2) {
    return 0ULL;
  }
  u64 store_tid = sc_rd32(prob_ptr, wrec);
  u64 j_tid = sc_rd32(prob_ptr, wrec + 4ULL);
  u64 srec = node_off + store_tid * 16ULL;
  u64 sw2 = sc_rd32(prob_ptr, srec + 8ULL);
  if ((sw2 & 0xFFFFULL) != SC_OP_ARRAY_STORE || (sw2 >> 16ULL) != SC_AR_POOLED ||
      sc_rd32(prob_ptr, srec + 4ULL) != 3ULL) {
    return 0ULL;
  }
  u64 base_a = sc_rd32(prob_ptr, pool_off + sc_rd32(prob_ptr, srec) * 4ULL);
  u64 rrec = node_off + r_tid * 16ULL;
  u64 rw2 = sc_rd32(prob_ptr, rrec + 8ULL);
  if ((rw2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (rw2 >> 16ULL) != SC_AR_INLINE2) {
    return 0ULL;
  }
  if (sc_rd32(prob_ptr, rrec) == base_a && sc_rd32(prob_ptr, rrec + 4ULL) == j_tid) {
    return 1ULL;
  }
  return 0ULL;
}

u64 sc_arr_try_row2_lit(u64 prob_ptr, u64 node_off, u64 pool_off, u64 lit_tid) {
  u64 inner = sc_arr_unwrap_not(prob_ptr, node_off, lit_tid);
  u64 atom = (inner != SC_NONE_ID) ? inner : lit_tid;
  u64 rec = node_off + atom * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if ((op != SC_OP_EQ && op != SC_OP_DISTINCT) || ar != SC_AR_INLINE2) {
    return SC_PAIR_NONE;
  }
  u64 x = sc_rd32(prob_ptr, rec);
  u64 y = sc_rd32(prob_ptr, rec + 4ULL);
  if (sc_arr_match_row2_dir(prob_ptr, node_off, pool_off, x, y) == 1ULL) {
    return x | (y << 32ULL);
  }
  if (sc_arr_match_row2_dir(prob_ptr, node_off, pool_off, y, x) == 1ULL) {
    return y | (x << 32ULL);
  }
  return SC_PAIR_NONE;
}

u64 sc_arr_find_row2_cand(u64 state_ptr, u64 soff, u64 concl) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 c0 = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off, concl);
  if (c0 != SC_PAIR_NONE) { return c0; }
  u64 cur = concl;
  u64 cw2 = sc_rd32(prob_ptr, node_off + concl * 16ULL + 8ULL);
  if ((cw2 & 0xFFFFULL) == SC_OP_IMPLIES && (cw2 >> 16ULL) == SC_AR_INLINE2) {
    u64 h0 = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off,
                                 sc_rd32(prob_ptr, node_off + concl * 16ULL));
    if (h0 != SC_PAIR_NONE) { return h0; }
    cur = sc_rd32(prob_ptr, node_off + concl * 16ULL + 4ULL);
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 ch = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off, cur);
    if (ch != SC_PAIR_NONE) { return ch; }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { budget = 0ULL; }
    else {
      u64 ar = w2 >> 16ULL;
      if (ar == SC_AR_INLINE2) {
        u64 l0 = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off, sc_rd32(prob_ptr, rec));
        if (l0 != SC_PAIR_NONE) { return l0; }
        cur = sc_rd32(prob_ptr, rec + 4ULL);
      } else if (ar == SC_AR_POOLED) {
        u64 po = sc_rd32(prob_ptr, rec);
        u64 len = sc_rd32(prob_ptr, rec + 4ULL);
        u64 k = 0ULL;
        while (k < len) {
          u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
          u64 cl = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off, lk);
          if (cl != SC_PAIR_NONE) { return cl; }
          k = k + 1ULL;
        }
        budget = 0ULL;
      } else {
        budget = 0ULL;
      }
    }
  }
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 p = 0ULL;
  while (p < np) {
    u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
    u64 ftid = (u64)facts[pid];
    if (ftid != SC_NONE_ID && ftid < st->n_prob_nodes) {
      u64 cf = sc_arr_try_row2_lit(prob_ptr, node_off, pool_off, ftid);
      if (cf != SC_PAIR_NONE) { return cf; }
    }
    p = p + 1ULL;
  }
  return SC_PAIR_NONE;
}

u64 sc_arr_verify_row2(u64 state_ptr, u64 soff, u64 sel_w, u64 sel_r) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  if (sel_w >= st->n_prob_nodes || sel_r >= st->n_prob_nodes) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  if (sc_arr_match_row2_dir(prob_ptr, node_off, pool_off, sel_w, sel_r) == 0ULL) {
    return 0ULL;
  }
  u64 wrec = node_off + sel_w * 16ULL;
  u64 store_tid = sc_rd32(prob_ptr, wrec);
  u64 j_tid = sc_rd32(prob_ptr, wrec + 4ULL);
  u64 spo = sc_rd32(prob_ptr, node_off + store_tid * 16ULL);
  u64 i_tid = sc_rd32(prob_ptr, pool_off + (spo + 1ULL) * 4ULL);
  if (sc_arr_justify_eq(state_ptr, soff, i_tid, j_tid, 1ULL) == 0ULL) { return 0ULL; }
  return sc_arr_justify_eq(state_ptr, soff, sel_w, sel_r, 1ULL);
}

u64 sc_arr_try_ext_lit(u64 prob_ptr, u64 node_off, u64 lit_tid) {
  u64 inner = sc_arr_unwrap_not(prob_ptr, node_off, lit_tid);
  u64 atom = (inner != SC_NONE_ID) ? inner : lit_tid;
  u64 want_op = (inner != SC_NONE_ID) ? SC_OP_EQ : SC_OP_DISTINCT;
  u64 rec = node_off + atom * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) != want_op || (w2 >> 16ULL) != SC_AR_INLINE2) {
    return SC_PAIR_NONE;
  }
  u64 x = sc_rd32(prob_ptr, rec);
  u64 y = sc_rd32(prob_ptr, rec + 4ULL);
  u64 xrec = node_off + x * 16ULL;
  u64 yrec = node_off + y * 16ULL;
  u64 xw2 = sc_rd32(prob_ptr, xrec + 8ULL);
  u64 yw2 = sc_rd32(prob_ptr, yrec + 8ULL);
  if ((xw2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (xw2 >> 16ULL) != SC_AR_INLINE2 ||
      (yw2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (yw2 >> 16ULL) != SC_AR_INLINE2) {
    return SC_PAIR_NONE;
  }
  u64 ax = sc_rd32(prob_ptr, xrec);
  u64 kx = sc_rd32(prob_ptr, xrec + 4ULL);
  u64 ay = sc_rd32(prob_ptr, yrec);
  u64 ky = sc_rd32(prob_ptr, yrec + 4ULL);
  if (kx != ky) { return SC_PAIR_NONE; }
  u64 krec = node_off + kx * 16ULL;
  u64 kw2 = sc_rd32(prob_ptr, krec + 8ULL);
  if ((kw2 & 0xFFFFULL) != SC_OP_ARRAY_DEQ_DIFF || (kw2 >> 16ULL) != SC_AR_INLINE2) {
    return SC_PAIR_NONE;
  }
  u64 da = sc_rd32(prob_ptr, krec);
  u64 db = sc_rd32(prob_ptr, krec + 4ULL);
  if (ax == da && ay == db) { return x | (y << 32ULL); }
  if (ay == da && ax == db) { return y | (x << 32ULL); }
  return SC_PAIR_NONE;
}

u64 sc_arr_find_ext_cand(u64 prob_ptr, u64 node_off, u64 pool_off, u64 concl) {
  u64 cur = concl;
  u64 cw2 = sc_rd32(prob_ptr, node_off + concl * 16ULL + 8ULL);
  if ((cw2 & 0xFFFFULL) == SC_OP_IMPLIES && (cw2 >> 16ULL) == SC_AR_INLINE2) {
    cur = sc_rd32(prob_ptr, node_off + concl * 16ULL + 4ULL);
  }
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 ch = sc_arr_try_ext_lit(prob_ptr, node_off, cur);
    if (ch != SC_PAIR_NONE) { return ch; }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return SC_PAIR_NONE; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_arr_try_ext_lit(prob_ptr, node_off, sc_rd32(prob_ptr, rec));
      if (l0 != SC_PAIR_NONE) { return l0; }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        u64 cl = sc_arr_try_ext_lit(prob_ptr, node_off, lk);
        if (cl != SC_PAIR_NONE) { return cl; }
        k = k + 1ULL;
      }
      return SC_PAIR_NONE;
    } else {
      return SC_PAIR_NONE;
    }
  }
  return SC_PAIR_NONE;
}

u64 sc_arr_verify_ext(u64 state_ptr, u64 soff, u64 sa_tid, u64 sb_tid) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  if (sa_tid >= st->n_prob_nodes || sb_tid >= st->n_prob_nodes) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 arec = node_off + sa_tid * 16ULL;
  u64 brec = node_off + sb_tid * 16ULL;
  u64 aw2 = sc_rd32(prob_ptr, arec + 8ULL);
  u64 bw2 = sc_rd32(prob_ptr, brec + 8ULL);
  if ((aw2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (aw2 >> 16ULL) != SC_AR_INLINE2 ||
      (bw2 & 0xFFFFULL) != SC_OP_ARRAY_SELECT || (bw2 >> 16ULL) != SC_AR_INLINE2) {
    return 0ULL;
  }
  u64 a_tid = sc_rd32(prob_ptr, arec);
  u64 k_tid = sc_rd32(prob_ptr, arec + 4ULL);
  u64 b_tid = sc_rd32(prob_ptr, brec);
  u64 k2_tid = sc_rd32(prob_ptr, brec + 4ULL);
  if (k_tid != k2_tid) { return 0ULL; }
  u64 krec = node_off + k_tid * 16ULL;
  u64 kw2 = sc_rd32(prob_ptr, krec + 8ULL);
  if ((kw2 & 0xFFFFULL) != SC_OP_ARRAY_DEQ_DIFF || (kw2 >> 16ULL) != SC_AR_INLINE2) {
    return 0ULL;
  }
  if (sc_rd32(prob_ptr, krec) != a_tid || sc_rd32(prob_ptr, krec + 4ULL) != b_tid) {
    return 0ULL;
  }
  if (sc_arr_justify_eq(state_ptr, soff, a_tid, b_tid, 1ULL) == 0ULL) { return 0ULL; }
  return sc_arr_justify_eq(state_ptr, soff, sa_tid, sb_tid, 0ULL);
}

u64 sc_check_array(u64 state_ptr, u64 step_idx) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_words = sc_rd32(cert_ptr, 32ULL);
  u64 soff = sc_find_step_off(cert_ptr, step_off, step_words, step_idx);
  if (soff == 0ULL) { return 0ULL; }
  u64 w0 = sc_rd32(cert_ptr, soff);
  u64 opc = w0 & 0xFFFFULL;
  u64 flags = w0 >> 16ULL;
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  if (flags != 0ULL || opc < SC_STEP_ARRAYS_ROW || opc > SC_STEP_ARRAYS_EXT) {
    return 0ULL;
  }
  if (concl >= st->n_prob_nodes) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  if (opc == SC_STEP_ARRAYS_ROW1) {
    return sc_arr_check_row1(state_ptr, soff, concl);
  }
  if (opc == SC_STEP_ARRAYS_ROW || opc == SC_STEP_ARRAYS_ROW_CONTRA) {
    u64 pair = sc_arr_find_row2_cand(state_ptr, soff, concl);
    if (pair == SC_PAIR_NONE) { return 0ULL; }
    return sc_arr_verify_row2(state_ptr, soff, pair & 0xFFFFFFFFULL, pair >> 32ULL);
  }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 epair = sc_arr_find_ext_cand(prob_ptr, node_off, pool_off, concl);
  if (epair == SC_PAIR_NONE) { return 0ULL; }
  return sc_arr_verify_ext(state_ptr, soff, epair & 0xFFFFFFFFULL, epair >> 32ULL);
}
"

end

end LeanQbe.T.Examples.Sundance.Check.RulesArray
