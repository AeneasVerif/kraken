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
# Sundance UF (`CC01`), Linear Arithmetic (`LFK1`/`ORD1`) & LIA B&B Dispatchers (`SubCcLfk`)

Extended C0 implementations of:
- Shared clause/premise justification helpers (`sc_eq_matches`, `sc_justify_eq`,
  `sc_lin_accum_expr`, `sc_match_lin_atom`, `sc_justify_lfk_hyp`)
- `sc_check_sub_cc` (links directly to verified `cc_solve_bytes`, `cert_len = 0`)
- `sc_check_sub_lfk` (links directly to verified `lfk_check_bytes` for `flags = 0` `LFK1`
  and verified `order_check_unsat_bytes` for `flags = 1` `ORD1`)
- `sc_check_sub_lia_bb` (Phase-1 iterative B&B split-tree checker for `StepOp.subLia`
  `flags = 0`, calling verified `lfk_check_bytes` at leaves; `flags = 1` reserved `Cutsat`
  fails closed).

Zero recursion, `<= 6` arguments per function, strictly data-pure public interface.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.SubCcLfk

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! sub_cc_lfk "
#include \"sundance_check_internal.h\"

extern u64 sc_align8(u64 n);
extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_rd64(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx);
extern u64 sc_check_prob_typed(u64 prob_ptr, u64 upto);
extern u64 sc_unwrap_not(u64 prob_ptr, u64 node_off, u64 tid);

extern u64 cc_solve_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                          u64 work_ptr, u64 work_len);
extern u64 lfk_check_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                           u64 work_ptr, u64 work_len);
extern u64 order_check_unsat_bytes(u64 prob_ptr, u64 prob_len, u64 aux_ptr, u64 aux_len,
                                   u64 work_ptr, u64 work_len);

u64 sc_eq_matches(u64 prob_ptr, u64 node_off, u64 tid, u64 t1, u64 t2, u64 want_op) {
  u64 rec = node_off + tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) != want_op || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 a = sc_rd32(prob_ptr, rec);
  u64 b = sc_rd32(prob_ptr, rec + 4ULL);
  if ((a == t1 && b == t2) || (a == t2 && b == t1)) { return 1ULL; }
  return 0ULL;
}

u64 sc_lit_justifies_eq(u64 prob_ptr, u64 node_off, u64 tid,
                        u64 t1, u64 t2, u64 is_diseq) {
  if (is_diseq == 0ULL) {
    return sc_eq_matches(prob_ptr, node_off, tid, t1, t2, SC_OP_EQ);
  }
  if (sc_eq_matches(prob_ptr, node_off, tid, t1, t2, SC_OP_DISTINCT) == 1ULL) { return 1ULL; }
  u64 inner = sc_unwrap_not(prob_ptr, node_off, tid);
  if (inner == SC_NONE_ID) { return 0ULL; }
  return sc_eq_matches(prob_ptr, node_off, inner, t1, t2, SC_OP_EQ);
}

u64 sc_justify_eq(u64 state_ptr, u64 soff, u64 t1, u64 t2, u64 is_diseq) {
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
      if (sc_lit_justifies_eq(prob_ptr, node_off, ftid, t1, t2, is_diseq) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1ULL;
  }
  u64 want_in_concl = (is_diseq == 0ULL) ? 1ULL : 0ULL;
  u64 cur = concl;
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (sc_lit_justifies_eq(prob_ptr, node_off, cur, t1, t2, want_in_concl) == 1ULL) {
      return 1ULL;
    }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      if (sc_lit_justifies_eq(prob_ptr, node_off, l0, t1, t2, want_in_concl) == 1ULL) {
        return 1ULL;
      }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_lit_justifies_eq(prob_ptr, node_off, lk, t1, t2, want_in_concl) == 1ULL) {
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

u64 sc_check_sub_cc(u64 state_ptr, u64 step_idx) {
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
  if (opc != SC_STEP_SUB_CC || flags != 0ULL || na != 4ULL) { return 0ULL; }
  if (concl >= st->n_prob_nodes || st->sub_work_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 cc_off = sc_rd32(cert_ptr, aoff);
  u64 cc_len = sc_rd32(cert_ptr, aoff + 4ULL);
  u64 map_off = sc_rd32(cert_ptr, aoff + 8ULL);
  u64 n_cc = sc_rd32(cert_ptr, aoff + 12ULL);
  if (cc_off > aux_bytes || cc_len > aux_bytes - cc_off) { return 0ULL; }
  if ((cc_len & 3ULL) != 0ULL || cc_len < 24ULL) { return 0ULL; }
  if (n_cc == 0ULL || n_cc > SC_MAX_COUNT) { return 0ULL; }
  if (map_off > aux_bytes || n_cc * 4ULL > aux_bytes - map_off) { return 0ULL; }
  u64 cc_ptr = cert_ptr + aux_base + cc_off;
  u64 map_ptr = cert_ptr + aux_base + map_off;
  if (sc_rd32(cc_ptr, 0ULL) != SC_CC01_MAGIC) { return 0ULL; }
  if (sc_rd32(cc_ptr, 4ULL) != n_cc) { return 0ULL; }
  u64 n_eqs = sc_rd32(cc_ptr, 8ULL);
  u64 n_diseqs = sc_rd32(cc_ptr, 12ULL);
  u64 glhs = sc_rd32(cc_ptr, 16ULL);
  u64 grhs = sc_rd32(cc_ptr, 20ULL);
  if (n_eqs > SC_MAX_COUNT || n_diseqs > SC_MAX_COUNT) { return 0ULL; }
  if (cc_len != (6ULL + 4ULL * n_cc + 2ULL * n_eqs + 2ULL * n_diseqs) * 4ULL) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 u = 0ULL;
  while (u < n_cc) {
    u64 tid = sc_rd32(map_ptr, u * 4ULL);
    if (tid >= st->n_prob_nodes) { return 0ULL; }
    u64 tag = sc_rd32(cc_ptr, (6ULL + 4ULL * u) * 4ULL);
    u64 csym = sc_rd32(cc_ptr, (6ULL + 4ULL * u + 1ULL) * 4ULL);
    u64 ca0 = sc_rd32(cc_ptr, (6ULL + 4ULL * u + 2ULL) * 4ULL);
    u64 ca1 = sc_rd32(cc_ptr, (6ULL + 4ULL * u + 3ULL) * 4ULL);
    if (tag == 0ULL) {
      if (csym != tid) { return 0ULL; }
    } else if (tag == 1ULL) {
      if (ca0 >= u || csym >= n_syms) { return 0ULL; }
      u64 sw1 = sc_rd32(prob_ptr, sym_off + csym * 16ULL + 4ULL);
      if ((sw1 >> 8ULL) != 1ULL) { return 0ULL; }
      u64 rec = node_off + tid * 16ULL;
      u64 nw2 = sc_rd32(prob_ptr, rec + 8ULL);
      if ((nw2 & 0xFFFFULL) != SC_OP_SYMAPP || (nw2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
      u64 po = sc_rd32(prob_ptr, rec);
      if (sc_rd32(prob_ptr, rec + 4ULL) != 2ULL) { return 0ULL; }
      if (sc_rd32(prob_ptr, pool_off + po * 4ULL) != csym) { return 0ULL; }
      if (sc_rd32(prob_ptr, pool_off + (po + 1ULL) * 4ULL) != sc_rd32(map_ptr, ca0 * 4ULL)) {
        return 0ULL;
      }
    } else if (tag == 2ULL) {
      if (ca0 >= u || ca1 >= u || csym >= n_syms) { return 0ULL; }
      u64 sw1 = sc_rd32(prob_ptr, sym_off + csym * 16ULL + 4ULL);
      if ((sw1 >> 8ULL) != 2ULL) { return 0ULL; }
      u64 rec = node_off + tid * 16ULL;
      u64 nw2 = sc_rd32(prob_ptr, rec + 8ULL);
      if ((nw2 & 0xFFFFULL) != SC_OP_SYMAPP || (nw2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
      u64 po = sc_rd32(prob_ptr, rec);
      if (sc_rd32(prob_ptr, rec + 4ULL) != 3ULL) { return 0ULL; }
      if (sc_rd32(prob_ptr, pool_off + po * 4ULL) != csym) { return 0ULL; }
      if (sc_rd32(prob_ptr, pool_off + (po + 1ULL) * 4ULL) != sc_rd32(map_ptr, ca0 * 4ULL)) {
        return 0ULL;
      }
      if (sc_rd32(prob_ptr, pool_off + (po + 2ULL) * 4ULL) != sc_rd32(map_ptr, ca1 * 4ULL)) {
        return 0ULL;
      }
    } else {
      return 0ULL;
    }
    u = u + 1ULL;
  }
  u64 k = 0ULL;
  while (k < n_eqs) {
    u64 eu = sc_rd32(cc_ptr, (6ULL + 4ULL * n_cc + 2ULL * k) * 4ULL);
    u64 ev = sc_rd32(cc_ptr, (6ULL + 4ULL * n_cc + 2ULL * k + 1ULL) * 4ULL);
    if (eu >= n_cc || ev >= n_cc) { return 0ULL; }
    if (sc_justify_eq(state_ptr, soff, sc_rd32(map_ptr, eu * 4ULL),
                      sc_rd32(map_ptr, ev * 4ULL), 0ULL) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  if (n_diseqs > 0ULL) {
    u64 j = 0ULL;
    while (j < n_diseqs) {
      u64 du = sc_rd32(cc_ptr, (6ULL + 4ULL * n_cc + 2ULL * n_eqs + 2ULL * j) * 4ULL);
      u64 dv = sc_rd32(cc_ptr, (6ULL + 4ULL * n_cc + 2ULL * n_eqs + 2ULL * j + 1ULL) * 4ULL);
      if (du >= n_cc || dv >= n_cc) { return 0ULL; }
      if (sc_justify_eq(state_ptr, soff, sc_rd32(map_ptr, du * 4ULL),
                        sc_rd32(map_ptr, dv * 4ULL), 1ULL) == 0ULL) {
        return 0ULL;
      }
      j = j + 1ULL;
    }
  } else {
    if (glhs >= n_cc || grhs >= n_cc) { return 0ULL; }
    if (sc_justify_eq(state_ptr, soff, sc_rd32(map_ptr, glhs * 4ULL),
                      sc_rd32(map_ptr, grhs * 4ULL), 1ULL) == 0ULL) {
      return 0ULL;
    }
  }
  return cc_solve_bytes(cc_ptr, cc_len, 0ULL, 0ULL,
                        st->work_ptr + st->sub_work_off, st->sub_work_len);
}

u64 sc_lin_mul_i64(i64 a, i64 b) {
  if (a <= -0x10000000000000LL || a >= 0x10000000000000LL ||
      b <= -0x10000000000000LL || b >= 0x10000000000000LL) {
    return 0ULL;
  }
  i64 prod = 0LL;
  if (a == 1LL) {
    prod = b;
  } else if (a == -1LL) {
    prod = -b;
  } else if (b == 1LL) {
    prod = a;
  } else if (b == -1LL) {
    prod = -a;
  } else {
    if (a <= -0x10000000LL || a >= 0x10000000LL ||
        b <= -0x10000000LL || b >= 0x10000000LL) {
      return 0ULL;
    }
    prod = a * b;
    if (prod <= -0x10000000000000LL || prod >= 0x10000000000000LL) {
      return 0ULL;
    }
  }
  return 1ULL | (((u64)(prod + 0x10000000000000LL)) << 1ULL);
}

u64 sc_lin_read_const(u64 prob_ptr, u64 node_off, u64 lit_off, u64 n_lit,
                      u64 tid, u64 arith_sort) {
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (arith_sort != 0ULL && ar == SC_AR_INLINE1 && op == SC_OP_TO_REAL) {
    rec = node_off + a0 * 16ULL;
    a0 = sc_rd32(prob_ptr, rec);
    a1 = sc_rd32(prob_ptr, rec + 4ULL);
    w2 = sc_rd32(prob_ptr, rec + 8ULL);
    op = w2 & 0xFFFFULL;
    ar = w2 >> 16ULL;
  }
  if (ar != SC_AR_LITERAL) { return 0ULL; }
  if (op == SC_OP_INT_POS && a1 == 0ULL && a0 <= n_lit) {
    return 1ULL | (0x10000000000000ULL << 1ULL);
  }
  if ((op == SC_OP_INT_POS || op == SC_OP_INT_NEG) && a1 == 1ULL && a0 < n_lit) {
    u64 mag = sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
    if (op == SC_OP_INT_NEG && mag == 0ULL) { return 0ULL; }
    if (mag >= 0x10000000000000ULL) { return 0ULL; }
    return (op == SC_OP_INT_POS) ? (1ULL | ((mag + 0x10000000000000ULL) << 1ULL))
                                 : (1ULL | ((0x10000000000000ULL - mag) << 1ULL));
  }
  if (arith_sort == 0ULL) { return 0ULL; }
  if (op == SC_OP_REAL_LIT && a1 == 0ULL && a0 <= n_lit) {
    return 1ULL | (0x10000000000000ULL << 1ULL);
  }
  if (op == SC_OP_REAL_LIT && a1 == 3ULL && a0 <= n_lit && 3ULL <= n_lit - a0) {
    u64 hdr = sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
    u64 mag = sc_rd64(prob_ptr, lit_off + (a0 + 1ULL) * 8ULL);
    u64 den = sc_rd64(prob_ptr, lit_off + (a0 + 2ULL) * 8ULL);
    if ((hdr != 2ULL && hdr != 3ULL) || mag == 0ULL || mag >= 0x10000000000000ULL || den != 1ULL) {
      return 0ULL;
    }
    return (hdr == 2ULL) ? (1ULL | ((mag + 0x10000000000000ULL) << 1ULL))
                         : (1ULL | ((0x10000000000000ULL - mag) << 1ULL));
  }
  return 0ULL;
}

u64 sc_lin_accum_expr(u64 prob_ptr, u64 root_tid, i64 scale,
                      u64 vmap_ptr, u64 nv_and_sort, u64 scratch_ptr) {
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = nv_and_sort >> 32ULL;
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  i64 *acc = (i64 *)scratch_ptr;
  u64 *stk = (u64 *)(scratch_ptr + n_vars * 8ULL);
  stk[0] = root_tid;
  stk[1] = (u64)scale;
  u64 sp = 1ULL;
  u64 budget = 256ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u64 tid = stk[sp * 2ULL];
    i64 sc = (i64)stk[sp * 2ULL + 1ULL];
    if (sc <= -0x10000000000000LL || sc >= 0x10000000000000LL) { return 0ULL; }
    u64 matched_var = 0ULL;
    u64 v = 1ULL;
    while (v < n_vars) {
      if (sc_rd32(vmap_ptr, (1ULL + v) * 4ULL) == tid) {
        i64 nv = acc[v] + sc;
        if (nv <= -0x10000000000000LL || nv >= 0x10000000000000LL) { return 0ULL; }
        acc[v] = nv;
        matched_var = 1ULL;
        v = n_vars;
      } else {
        v = v + 1ULL;
      }
    }
    if (matched_var == 0ULL) {
      u64 cenc = sc_lin_read_const(prob_ptr, node_off, lit_off, n_lit, tid, arith_sort);
      if ((cenc & 1ULL) == 1ULL) {
        i64 cv = (i64)(cenc >> 1ULL) - 0x10000000000000LL;
        u64 penc = sc_lin_mul_i64(sc, cv);
        if ((penc & 1ULL) == 0ULL) { return 0ULL; }
        i64 prod = (i64)(penc >> 1ULL) - 0x10000000000000LL;
        i64 nv = acc[0] + prod;
        if (nv <= -0x10000000000000LL || nv >= 0x10000000000000LL) { return 0ULL; }
        acc[0] = nv;
      } else {
        u64 rec = node_off + tid * 16ULL;
        u64 a0 = sc_rd32(prob_ptr, rec);
        u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
        u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
        u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
        u64 op = w2 & 0xFFFFULL;
        u64 ar = w2 >> 16ULL;
        if (arith_sort != 0ULL && ar == SC_AR_INLINE1 && op == SC_OP_TO_REAL) {
          if (sp >= 64ULL) { return 0ULL; }
          stk[sp * 2ULL] = a0;
          stk[sp * 2ULL + 1ULL] = (u64)sc;
          sp = sp + 1ULL;
        } else {
          u64 tid_sk = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
          u64 use_int = (arith_sort == 0ULL || tid_sk == SC_SORT_INT) ? 1ULL : 0ULL;
          u64 op_neg = (use_int == 1ULL) ? SC_OP_INT_NEGOP : SC_OP_REAL_NEGOP;
          u64 op_add = (use_int == 1ULL) ? SC_OP_INT_ADD : SC_OP_REAL_ADD;
          u64 op_sub = (use_int == 1ULL) ? SC_OP_INT_SUB : SC_OP_REAL_SUB;
          u64 op_mul = (use_int == 1ULL) ? SC_OP_INT_MUL : SC_OP_REAL_MUL;
          if (ar == SC_AR_INLINE1 && op == op_neg) {
            if (sp >= 64ULL) { return 0ULL; }
            stk[sp * 2ULL] = a0;
            stk[sp * 2ULL + 1ULL] = (u64)(-sc);
            sp = sp + 1ULL;
          } else if (ar == SC_AR_INLINE2 && op == op_add) {
            if (sp + 2ULL > 64ULL) { return 0ULL; }
            stk[sp * 2ULL] = a0;
            stk[sp * 2ULL + 1ULL] = (u64)sc;
            stk[(sp + 1ULL) * 2ULL] = a1;
            stk[(sp + 1ULL) * 2ULL + 1ULL] = (u64)sc;
            sp = sp + 2ULL;
          } else if (ar == SC_AR_POOLED && op == op_add) {
            if (sp + a1 > 64ULL) { return 0ULL; }
            u64 k = 0ULL;
            while (k < a1) {
              stk[sp * 2ULL] = sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL);
              stk[sp * 2ULL + 1ULL] = (u64)sc;
              sp = sp + 1ULL;
              k = k + 1ULL;
            }
          } else if (ar == SC_AR_INLINE2 && op == op_sub) {
            if (sp + 2ULL > 64ULL) { return 0ULL; }
            stk[sp * 2ULL] = a0;
            stk[sp * 2ULL + 1ULL] = (u64)sc;
            stk[(sp + 1ULL) * 2ULL] = a1;
            stk[(sp + 1ULL) * 2ULL + 1ULL] = (u64)(-sc);
            sp = sp + 2ULL;
          } else if (ar == SC_AR_INLINE2 && op == op_mul) {
            u64 c0 = sc_lin_read_const(prob_ptr, node_off, lit_off, n_lit, a0, arith_sort);
            u64 c1 = sc_lin_read_const(prob_ptr, node_off, lit_off, n_lit, a1, arith_sort);
            if ((c0 & 1ULL) == 1ULL && sp < 64ULL) {
              i64 cv = (i64)(c0 >> 1ULL) - 0x10000000000000LL;
              u64 nenc = sc_lin_mul_i64(sc, cv);
              if ((nenc & 1ULL) == 0ULL) { return 0ULL; }
              i64 nsc = (i64)(nenc >> 1ULL) - 0x10000000000000LL;
              stk[sp * 2ULL] = a1;
              stk[sp * 2ULL + 1ULL] = (u64)nsc;
              sp = sp + 1ULL;
            } else if ((c1 & 1ULL) == 1ULL && sp < 64ULL) {
              i64 cv = (i64)(c1 >> 1ULL) - 0x10000000000000LL;
              u64 nenc = sc_lin_mul_i64(sc, cv);
              if ((nenc & 1ULL) == 0ULL) { return 0ULL; }
              i64 nsc = (i64)(nenc >> 1ULL) - 0x10000000000000LL;
              stk[sp * 2ULL] = a0;
              stk[sp * 2ULL + 1ULL] = (u64)nsc;
              sp = sp + 1ULL;
            } else {
              return 0ULL;
            }
          } else {
            return 0ULL;
          }
        }
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}

u64 sc_match_lfk_atom(u64 prob_ptr, u64 atom_tid, u64 neg_and_sort,
                      u64 vmap_ptr, u64 hyp_ptr, u64 scratch_ptr) {
  u64 neg = neg_and_sort & 1ULL;
  u64 arith_sort = (neg_and_sort >> 1ULL) & 1ULL;
  u64 n_vars = neg_and_sort >> 32ULL;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 inner = sc_unwrap_not(prob_ptr, node_off, atom_tid);
  if (inner != SC_NONE_ID) {
    atom_tid = inner;
    neg = 1ULL - neg;
  }
  u64 rec = node_off + atom_tid * 16ULL;
  u64 lhs = sc_rd32(prob_ptr, rec);
  u64 rhs = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  if ((w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 lsid = sc_rd32(prob_ptr, node_off + lhs * 16ULL + 12ULL);
  u64 lsk = sc_rd32(prob_ptr, sort_off + lsid * 16ULL + 4ULL);
  if (arith_sort == 0ULL) {
    if (lsk != SC_SORT_INT) { return 0ULL; }
  } else {
    if (lsk != SC_SORT_INT && lsk != SC_SORT_REAL) { return 0ULL; }
  }
  u64 is_int_atom = (lsk == SC_SORT_INT) ? 1ULL : 0ULL;
  u64 hhdr = sc_rd64(hyp_ptr, 0ULL);
  u64 hkind = hhdr & 0xFFULL;
  u64 nt = hhdr >> 8ULL;
  u64 op_le = (is_int_atom == 1ULL) ? SC_OP_INT_LE : SC_OP_REAL_LE;
  u64 op_lt = (is_int_atom == 1ULL) ? SC_OP_INT_LT : SC_OP_REAL_LT;
  u64 op_ge = (is_int_atom == 1ULL) ? SC_OP_INT_GE : SC_OP_REAL_GE;
  u64 op_gt = (is_int_atom == 1ULL) ? SC_OP_INT_GT : SC_OP_REAL_GT;
  u64 rel = 3ULL;
  u64 a = lhs;
  u64 b = rhs;
  if (op == op_le) {
    if (neg == 0ULL) { rel = 0ULL; } else { rel = 1ULL; a = rhs; b = lhs; }
  } else if (op == op_lt) {
    if (neg == 0ULL) { rel = 1ULL; } else { rel = 0ULL; a = rhs; b = lhs; }
  } else if (op == op_ge) {
    if (neg == 0ULL) { rel = 0ULL; a = rhs; b = lhs; } else { rel = 1ULL; }
  } else if (op == op_gt) {
    if (neg == 0ULL) { rel = 1ULL; a = rhs; b = lhs; } else { rel = 0ULL; }
  } else if (op == SC_OP_EQ && neg == 0ULL) {
    rel = 2ULL;
  } else {
    return 0ULL;
  }
  u64 tight_add = 0ULL;
  if (hkind == 0ULL) {
    if (rel == 1ULL && is_int_atom == 1ULL) { tight_add = 1ULL; }
    else if (rel != 0ULL && rel != 2ULL) { return 0ULL; }
  } else if (hkind == 1ULL) {
    if (rel != 1ULL) { return 0ULL; }
  } else if (hkind == 2ULL) {
    if (rel != 2ULL) { return 0ULL; }
  } else {
    return 0ULL;
  }
  i64 *acc = (i64 *)scratch_ptr;
  u64 v = 0ULL;
  while (v < n_vars) { acc[v] = 0LL; v = v + 1ULL; }
  if (tight_add == 1ULL) { acc[0] = 1LL; }
  u64 nv_sort = n_vars | (arith_sort << 32ULL);
  if (sc_lin_accum_expr(prob_ptr, a, 1LL, vmap_ptr, nv_sort, scratch_ptr) == 0ULL) {
    return 0ULL;
  }
  if (sc_lin_accum_expr(prob_ptr, b, -1LL, vmap_ptr, nv_sort, scratch_ptr) == 0ULL) {
    return 0ULL;
  }
  u64 j = 0ULL;
  while (j < nt) {
    u64 tv = sc_rd64(hyp_ptr, (1ULL + 2ULL * j) * 8ULL);
    i64 tc = (i64)sc_rd64(hyp_ptr, (2ULL + 2ULL * j) * 8ULL);
    if (tv >= n_vars) { return 0ULL; }
    if (tc <= -0x10000000000000LL || tc >= 0x10000000000000LL) { return 0ULL; }
    i64 nv = acc[tv] - tc;
    if (nv <= -0x10000000000000LL || nv >= 0x10000000000000LL) { return 0ULL; }
    acc[tv] = nv;
    j = j + 1ULL;
  }
  v = 0ULL;
  while (v < n_vars) {
    if (acc[v] != 0LL) { return 0ULL; }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 sc_justify_lfk_hyp(u64 state_ptr, u64 soff, u64 vmap_ptr,
                       u64 nv_and_sort, u64 hyp_ptr, u64 scratch_ptr) {
  u64 hhdr0 = sc_rd64(hyp_ptr, 0ULL);
  if ((hhdr0 & 0xFFULL) == 1ULL && (hhdr0 >> 8ULL) == 1ULL) {
    u64 tv0 = sc_rd64(hyp_ptr, 8ULL);
    i64 tc0 = (i64)sc_rd64(hyp_ptr, 16ULL);
    if (tv0 == 0ULL && tc0 < 0LL) { return 1ULL; }
  }
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = nv_and_sort >> 32ULL;
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 tag_pos = (arith_sort << 1ULL) | (n_vars << 32ULL);
  u64 tag_neg = 1ULL | (arith_sort << 1ULL) | (n_vars << 32ULL);
  u64 p = 0ULL;
  while (p < np) {
    u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
    u64 ftid = (u64)facts[pid];
    if (ftid != SC_NONE_ID && ftid < st->n_prob_nodes) {
      if (sc_match_lfk_atom(prob_ptr, ftid, tag_pos, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1ULL;
  }
  u64 cur = concl;
  u64 budget = 1024ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (sc_match_lfk_atom(prob_ptr, cur, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
      return 1ULL;
    }
    u64 rec = node_off + cur * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE2) {
      u64 l0 = sc_rd32(prob_ptr, rec);
      if (sc_match_lfk_atom(prob_ptr, l0, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = sc_rd32(prob_ptr, rec + 4ULL);
    } else if (ar == SC_AR_POOLED) {
      u64 po = sc_rd32(prob_ptr, rec);
      u64 len = sc_rd32(prob_ptr, rec + 4ULL);
      u64 k = 0ULL;
      while (k < len) {
        u64 lk = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
        if (sc_match_lfk_atom(prob_ptr, lk, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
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

u64 sc_validate_vmap(u64 prob_ptr, u64 vmap_ptr, u64 n_vars, u64 start_idx, u64 arith_sort) {
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 v = start_idx;
  while (v < n_vars) {
    u64 tid = sc_rd32(vmap_ptr, (1ULL + v) * 4ULL);
    if (tid >= n_nodes) { return 0ULL; }
    u64 sid = sc_rd32(prob_ptr, node_off + tid * 16ULL + 12ULL);
    u64 sk = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
    if (arith_sort == 0ULL) {
      if (sk != SC_SORT_INT) { return 0ULL; }
    } else {
      if (sk != SC_SORT_INT && sk != SC_SORT_REAL) { return 0ULL; }
    }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_ord_edges(u64 state_ptr, u64 soff, u64 ord_ptr,
                       u64 vmap_ptr, u64 nv_and_sort, u64 scratch_ptr) {
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = nv_and_sort >> 32ULL;
  u64 n_edges = sc_rd64(ord_ptr, 8ULL);
  u64 *tmp_hyp = (u64 *)scratch_ptr;
  u64 sub_scr = scratch_ptr + 64ULL;
  u64 e = 0ULL;
  while (e < n_edges) {
    u64 uv = sc_rd64(ord_ptr, (2ULL + 2ULL * e) * 8ULL);
    u64 eu = uv & 0xFFFFFFFFULL;
    u64 ev = uv >> 32ULL;
    i64 ek = (i64)sc_rd64(ord_ptr, (3ULL + 2ULL * e) * 8ULL);
    if (eu >= n_vars || ev >= n_vars) { return 0ULL; }
    if (ek <= -0x10000000000000LL || ek >= 0x10000000000000LL) { return 0ULL; }
    u64 nv1 = n_vars + 1ULL;
    tmp_hyp[0] = (3ULL << 8ULL);
    tmp_hyp[1] = eu + 1ULL;
    tmp_hyp[2] = 1ULL;
    tmp_hyp[3] = ev + 1ULL;
    tmp_hyp[4] = (u64)(-1LL);
    tmp_hyp[5] = 0ULL;
    tmp_hyp[6] = (u64)(-ek);
    if (sc_justify_lfk_hyp(state_ptr, soff, vmap_ptr,
                           nv1 | (arith_sort << 32ULL), (u64)tmp_hyp, sub_scr) == 0ULL) {
      return 0ULL;
    }
    e = e + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_sub_lfk(u64 state_ptr, u64 step_idx) {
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
  if (opc != SC_STEP_SUB_LFK || flags > 1ULL || na != 4ULL) { return 0ULL; }
  if (concl >= st->n_prob_nodes || st->sub_work_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 lp_off = sc_rd32(cert_ptr, aoff);
  u64 lp_len = sc_rd32(cert_ptr, aoff + 4ULL);
  u64 lc_off = sc_rd32(cert_ptr, aoff + 8ULL);
  u64 lc_len = sc_rd32(cert_ptr, aoff + 12ULL);
  if (lp_off > aux_bytes || lp_len > aux_bytes - lp_off) { return 0ULL; }
  if ((lp_len & 7ULL) != 0ULL || lp_len < 16ULL) { return 0ULL; }
  u64 lp_ptr = cert_ptr + aux_base + lp_off;
  if (flags == 0ULL) {
    if (lc_off > aux_bytes || lc_len > aux_bytes - lc_off) { return 0ULL; }
    if ((lc_len & 7ULL) != 0ULL || lc_len < 16ULL) { return 0ULL; }
    if (!(lp_off + lp_len <= lc_off || lc_off + lc_len <= lp_off)) { return 0ULL; }
    u64 h0 = sc_rd64(lp_ptr, 0ULL);
    u64 h1 = sc_rd64(lp_ptr, 8ULL);
    if ((h0 & 0xFFFFFFFFULL) != SC_LFK1_MAGIC) { return 0ULL; }
    u64 n_vars = h0 >> 32ULL;
    u64 n_hyps = h1 & 0xFFFFFFFFULL;
    if (n_vars == 0ULL || n_vars > 4096ULL || n_hyps == 0ULL) { return 0ULL; }
    u64 end_ab = (lp_off + lp_len > lc_off + lc_len) ? (lp_off + lp_len) : (lc_off + lc_len);
    u64 vmap_off = sc_align8(end_ab);
    if (vmap_off > aux_bytes || (n_vars + 1ULL) * 4ULL > aux_bytes - vmap_off) { return 0ULL; }
    u64 vmap_ptr = cert_ptr + aux_base + vmap_off;
    u64 arith_sort = sc_rd32(vmap_ptr, 0ULL);
    if (arith_sort > 1ULL) { return 0ULL; }
    if (sc_validate_vmap(prob_ptr, vmap_ptr, n_vars, 1ULL, arith_sort) == 0ULL) { return 0ULL; }
    if (st->sub_work_len < n_vars * 8ULL + 1024ULL) { return 0ULL; }
    u64 pos_w = 2ULL;
    u64 plen_w = lp_len >> 3ULL;
    u64 hi = 0ULL;
    while (hi < n_hyps) {
      if (pos_w >= plen_w) { return 0ULL; }
      u64 hhdr = sc_rd64(lp_ptr, pos_w * 8ULL);
      u64 nt = hhdr >> 8ULL;
      if ((hhdr & 0xFFULL) > 2ULL || nt >= 0x1000000ULL || nt > plen_w ||
          pos_w + 1ULL + 2ULL * nt > plen_w) { return 0ULL; }
      if (sc_justify_lfk_hyp(state_ptr, soff, vmap_ptr, n_vars | (arith_sort << 32ULL),
                             lp_ptr + pos_w * 8ULL,
                             st->work_ptr + st->sub_work_off) == 0ULL) {
        return 0ULL;
      }
      pos_w = pos_w + 1ULL + 2ULL * nt;
      hi = hi + 1ULL;
    }
    if (pos_w != plen_w) { return 0ULL; }
    u64 lfk_r = lfk_check_bytes(lp_ptr, lp_len, cert_ptr + aux_base + lc_off, lc_len,
                                st->work_ptr + st->sub_work_off, st->sub_work_len);
    return (lfk_r == 1ULL) ? 1ULL : 0ULL;
  }
  if (lc_len != 0ULL) { return 0ULL; }
  u64 oh0 = sc_rd64(lp_ptr, 0ULL);
  u64 n_edges = sc_rd64(lp_ptr, 8ULL);
  if ((oh0 & 0xFFFFFFFFULL) != SC_ORD1_MAGIC) { return 0ULL; }
  u64 n_vars = oh0 >> 32ULL;
  if (n_vars == 0ULL || n_vars > 4096ULL || n_edges > SC_MAX_COUNT) { return 0ULL; }
  if (lp_len != (2ULL + 2ULL * n_edges) * 8ULL) { return 0ULL; }
  u64 vmap_off = sc_align8(lp_off + lp_len);
  if (vmap_off > aux_bytes || (n_vars + 2ULL) * 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 vmap_ptr = cert_ptr + aux_base + vmap_off;
  u64 arith_sort = sc_rd32(vmap_ptr, 0ULL);
  if (arith_sort > 1ULL) { return 0ULL; }
  if (sc_validate_vmap(prob_ptr, vmap_ptr, n_vars + 1ULL, 1ULL, arith_sort) == 0ULL) {
    return 0ULL;
  }
  if (st->sub_work_len < (n_vars + 1ULL) * 8ULL + 1088ULL) { return 0ULL; }
  if (sc_check_ord_edges(state_ptr, soff, lp_ptr, vmap_ptr,
                         n_vars | (arith_sort << 32ULL),
                         st->work_ptr + st->sub_work_off) == 0ULL) {
    return 0ULL;
  }
  u64 ord_r = order_check_unsat_bytes(lp_ptr, lp_len, 0ULL, 0ULL,
                                      st->work_ptr + st->sub_work_off, st->sub_work_len);
  return (ord_r == 1ULL) ? 1ULL : 0ULL;
}

u64 sc_match_bb_path_bound(u64 path_ptr, u64 depth, u64 vmap_ptr, u64 n_vars, u64 hyp_ptr) {
  u64 hhdr = sc_rd64(hyp_ptr, 0ULL);
  if ((hhdr & 0xFFULL) != 0ULL) { return 0ULL; }
  u64 nt = hhdr >> 8ULL;
  if (nt != 2ULL) { return 0ULL; }
  u64 v0 = sc_rd64(hyp_ptr, 8ULL);
  i64 c0 = (i64)sc_rd64(hyp_ptr, 16ULL);
  u64 v1 = sc_rd64(hyp_ptr, 24ULL);
  i64 c1 = (i64)sc_rd64(hyp_ptr, 32ULL);
  u64 var_idx = 0ULL;
  i64 var_c = 0LL;
  i64 cst_c = 0LL;
  if (v0 >= 1ULL && v0 < n_vars && v1 == 0ULL) {
    var_idx = v0; var_c = c0; cst_c = c1;
  } else if (v1 >= 1ULL && v1 < n_vars && v0 == 0ULL) {
    var_idx = v1; var_c = c1; cst_c = c0;
  } else {
    return 0ULL;
  }
  u64 var_tid = sc_rd32(vmap_ptr, (1ULL + var_idx) * 4ULL);
  u64 *p = (u64 *)path_ptr;
  u64 d = 0ULL;
  while (d < depth) {
    u64 pv = p[d * 3ULL];
    i64 pk = (i64)p[d * 3ULL + 1ULL];
    u64 pdir = p[d * 3ULL + 2ULL];
    if (pk <= -0x20000000000000LL || pk >= 0x20000000000000LL) { return 0ULL; }
    if (pv == var_tid) {
      if (pdir == 0ULL && var_c == 1LL && cst_c == -pk) { return 1ULL; }
      if (pdir == 1ULL && var_c == -1LL && cst_c == pk) { return 1ULL; }
    }
    d = d + 1ULL;
  }
  return 0ULL;
}

u64 sc_check_bb_leaf(u64 state_ptr, u64 soff, u64 node_ptr,
                     u64 path_ptr, u64 depth, u64 leaf_work) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 aux_base = sc_cert_section_off(cert_ptr, 6ULL);
  u64 aux_bytes = sc_rd32(cert_ptr, 44ULL);
  u64 lp_off = sc_rd32(node_ptr, 4ULL);
  u64 lp_len = sc_rd32(node_ptr, 8ULL);
  u64 lc_off = sc_rd32(node_ptr, 12ULL);
  u64 lc_len = sc_rd32(node_ptr, 16ULL);
  if (lp_off > aux_bytes || lp_len > aux_bytes - lp_off) { return 0ULL; }
  if (lc_off > aux_bytes || lc_len > aux_bytes - lc_off) { return 0ULL; }
  if ((lp_len & 7ULL) != 0ULL || lp_len < 16ULL) { return 0ULL; }
  if ((lc_len & 7ULL) != 0ULL || lc_len < 16ULL) { return 0ULL; }
  if (!(lp_off + lp_len <= lc_off || lc_off + lc_len <= lp_off)) { return 0ULL; }
  u64 lp_ptr = cert_ptr + aux_base + lp_off;
  u64 h0 = sc_rd64(lp_ptr, 0ULL);
  u64 h1 = sc_rd64(lp_ptr, 8ULL);
  if ((h0 & 0xFFFFFFFFULL) != SC_LFK1_MAGIC) { return 0ULL; }
  u64 n_vars = h0 >> 32ULL;
  u64 n_hyps = h1 & 0xFFFFFFFFULL;
  if (n_vars == 0ULL || n_vars > 4096ULL || n_hyps == 0ULL) { return 0ULL; }
  u64 end_ab = (lp_off + lp_len > lc_off + lc_len) ? (lp_off + lp_len) : (lc_off + lc_len);
  u64 vmap_off = sc_align8(end_ab);
  if (vmap_off > aux_bytes || (n_vars + 1ULL) * 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 vmap_ptr = cert_ptr + aux_base + vmap_off;
  u64 arith_sort = sc_rd32(vmap_ptr, 0ULL);
  if (arith_sort != 0ULL) { return 0ULL; }
  if (sc_validate_vmap(prob_ptr, vmap_ptr, n_vars, 1ULL, 0ULL) == 0ULL) { return 0ULL; }
  u64 leaf_wlen = (st->work_ptr + st->sub_work_off + st->sub_work_len) - leaf_work;
  if (leaf_wlen < n_vars * 8ULL + 1024ULL || leaf_wlen >= 0x100000000ULL) { return 0ULL; }
  u64 pos_w = 2ULL;
  u64 plen_w = lp_len >> 3ULL;
  u64 hi = 0ULL;
  while (hi < n_hyps) {
    if (pos_w >= plen_w) { return 0ULL; }
    u64 hhdr = sc_rd64(lp_ptr, pos_w * 8ULL);
    u64 nt = hhdr >> 8ULL;
    if ((hhdr & 0xFFULL) > 2ULL || nt >= 0x1000000ULL || nt > plen_w ||
        pos_w + 1ULL + 2ULL * nt > plen_w) { return 0ULL; }
    u64 hyp_ptr = lp_ptr + pos_w * 8ULL;
    if (sc_justify_lfk_hyp(state_ptr, soff, vmap_ptr, n_vars, hyp_ptr, leaf_work) == 0ULL) {
      if (sc_match_bb_path_bound(path_ptr, depth, vmap_ptr, n_vars, hyp_ptr) == 0ULL) {
        return 0ULL;
      }
    }
    pos_w = pos_w + 1ULL + 2ULL * nt;
    hi = hi + 1ULL;
  }
  if (pos_w != plen_w) { return 0ULL; }
  u64 lr = lfk_check_bytes(lp_ptr, lp_len, cert_ptr + aux_base + lc_off, lc_len,
                           leaf_work, leaf_wlen);
  return (lr == 1ULL) ? 1ULL : 0ULL;
}

u64 sc_check_sub_lia_bb(u64 state_ptr, u64 step_idx) {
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
  if (opc != SC_STEP_SUB_LIA || flags != 0ULL || na != 3ULL) { return 0ULL; }
  if (concl >= st->n_prob_nodes || st->sub_work_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 tree_off = sc_rd32(cert_ptr, aoff);
  u64 n_nodes = sc_rd32(cert_ptr, aoff + 4ULL);
  u64 root_idx = sc_rd32(cert_ptr, aoff + 8ULL);
  if (n_nodes == 0ULL || n_nodes > 4096ULL || root_idx >= n_nodes) { return 0ULL; }
  if (tree_off > aux_bytes || n_nodes * 24ULL > aux_bytes - tree_off) { return 0ULL; }
  u64 tree_ptr = cert_ptr + aux_base + tree_off;
  u64 i = 0ULL;
  while (i < n_nodes) {
    if (sc_rd32(tree_ptr, i * 24ULL) > 1ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  if (st->sub_work_len < 2048ULL) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  u64 base_w = st->work_ptr + st->sub_work_off;
  u64 *dfs_idx = (u64 *)base_w;
  u64 *dfs_st = (u64 *)(base_w + 256ULL);
  u64 path_ptr = base_w + 512ULL;
  u64 leaf_work = base_w + 1280ULL;
  dfs_idx[0] = root_idx;
  dfs_st[0] = 0ULL;
  u64 sp = 1ULL;
  u64 depth = 0ULL;
  u64 budget = 512ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    u64 idx = dfs_idx[sp - 1ULL];
    u64 phase = dfs_st[sp - 1ULL];
    u64 nptr = tree_ptr + idx * 24ULL;
    u64 tag = sc_rd32(nptr, 0ULL);
    if (tag == 0ULL) {
      if (sc_check_bb_leaf(state_ptr, soff, nptr, path_ptr, depth, leaf_work) == 0ULL) {
        return 0ULL;
      }
      sp = sp - 1ULL;
    } else {
      u64 var_tid = sc_rd32(nptr, 4ULL);
      u64 flit = sc_rd32(nptr, 8ULL);
      u64 sgn = sc_rd32(nptr, 12ULL);
      u64 lidx = sc_rd32(nptr, 16ULL);
      u64 ridx = sc_rd32(nptr, 20ULL);
      if (lidx >= idx || ridx >= idx || var_tid >= st->n_prob_nodes) { return 0ULL; }
      u64 vsid = sc_rd32(prob_ptr, node_off + var_tid * 16ULL + 12ULL);
      if (sc_rd32(prob_ptr, sort_off + vsid * 16ULL + 4ULL) != SC_SORT_INT) { return 0ULL; }
      if (flit >= n_lit || sgn > 1ULL) { return 0ULL; }
      u64 mag = sc_rd64(prob_ptr, lit_off + flit * 8ULL);
      if (mag >= 0x10000000000000ULL) { return 0ULL; }
      i64 kval = (sgn == 0ULL) ? (i64)mag : -(i64)mag;
      u64 *p = (u64 *)path_ptr;
      if (phase == 0ULL) {
        if (sp >= 32ULL || depth >= 32ULL) { return 0ULL; }
        dfs_st[sp - 1ULL] = 1ULL;
        p[depth * 3ULL] = var_tid;
        p[depth * 3ULL + 1ULL] = (u64)kval;
        p[depth * 3ULL + 2ULL] = 0ULL;
        depth = depth + 1ULL;
        dfs_idx[sp] = lidx;
        dfs_st[sp] = 0ULL;
        sp = sp + 1ULL;
      } else if (phase == 1ULL) {
        if (sp >= 32ULL || depth == 0ULL) { return 0ULL; }
        dfs_st[sp - 1ULL] = 2ULL;
        p[(depth - 1ULL) * 3ULL] = var_tid;
        p[(depth - 1ULL) * 3ULL + 1ULL] = (u64)(kval + 1LL);
        p[(depth - 1ULL) * 3ULL + 2ULL] = 1ULL;
        dfs_idx[sp] = ridx;
        dfs_st[sp] = 0ULL;
        sp = sp + 1ULL;
      } else {
        if (depth == 0ULL) { return 0ULL; }
        depth = depth - 1ULL;
        sp = sp - 1ULL;
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}
"

end

end LeanQbe.T.Examples.Sundance.Check.SubCcLfk
