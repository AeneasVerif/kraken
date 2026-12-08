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
# Sundance Built-in Tseitin, Datatype & Quantifier Rules (`Sundance/Check/Rules.lean`)

Extended C0 implementations of:
- `sc_check_tseitin` (all 21 Tseitin CNF axiom rules `0x0040..0x0054`, including both clausal
  tautology forms and direct `cnfAndPos` projection from a proven conjunction fact)
- `sc_check_dt_quant` (algebraic datatype rules `0x00D0..0x00D8` over `PROB.DT` and quantifier
  rules `0x00C0..0x00C2` via an iterative zero-recursion substitution worklist in `sub_work`).

Zero recursion, `<= 6` arguments per function, strictly data-pure public interface.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.Rules

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! rules "
#include \"sundance_check_internal.h\"

extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx);
extern u64 sc_check_prob_typed(u64 prob_ptr, u64 upto);

u64 sc_match_not(u64 prob_ptr, u64 node_off, u64 tid, u64 inner) {
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) == SC_OP_NOT && (w2 >> 16ULL) == SC_AR_INLINE1 && a0 == inner) {
    return 1ULL;
  }
  return 0ULL;
}

u64 sc_unwrap_not(u64 prob_ptr, u64 node_off, u64 tid) {
  u64 rec = node_off + tid * 16ULL;
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  if ((w2 & 0xFFFFULL) == SC_OP_NOT && (w2 >> 16ULL) == SC_AR_INLINE1) {
    return sc_rd32(prob_ptr, rec);
  }
  return SC_NONE_ID;
}

u64 sc_is_fact_proven(u64 facts_ptr, u64 step_idx, u64 tid) {
  if (tid == SC_NONE_ID) { return 0ULL; }
  u32 *facts = (u32 *)facts_ptr;
  u64 k = 0ULL;
  while (k < step_idx) {
    if ((u64)facts[k] == tid) { return 1ULL; }
    k = k + 1ULL;
  }
  return 0ULL;
}

u64 sc_child_in_op(u64 prob_ptr, u64 node_off, u64 pool_off,
                   u64 parent_tid, u64 want_op, u64 child_tid) {
  u64 rec = node_off + parent_tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (op != want_op) { return 0ULL; }
  if (ar == SC_AR_INLINE2) {
    return (a0 == child_tid || a1 == child_tid) ? 1ULL : 0ULL;
  }
  if (ar == SC_AR_POOLED) {
    u64 k = 0ULL;
    while (k < a1) {
      if (sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL) == child_tid) { return 1ULL; }
      k = k + 1ULL;
    }
  }
  return 0ULL;
}

u64 sc_check_tseitin_2lit(u64 prob_ptr, u64 node_off, u64 pool_off,
                          u64 opc, u64 l0, u64 l1) {
  if (opc == SC_STEP_CNF_AND_POS) {
    u64 a = sc_unwrap_not(prob_ptr, node_off, l0);
    if (a == SC_NONE_ID) { return 0ULL; }
    return sc_child_in_op(prob_ptr, node_off, pool_off, a, SC_OP_AND, l1);
  }
  if (opc == SC_STEP_CNF_OR_NEG) {
    u64 p = sc_unwrap_not(prob_ptr, node_off, l1);
    if (p == SC_NONE_ID) { return 0ULL; }
    return sc_child_in_op(prob_ptr, node_off, pool_off, l0, SC_OP_OR, p);
  }
  if (opc == SC_STEP_CNF_IMP_NEG1) {
    u64 rec = node_off + l0 * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_IMPLIES || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    return (sc_rd32(prob_ptr, rec) == l1) ? 1ULL : 0ULL;
  }
  if (opc == SC_STEP_CNF_IMP_NEG2) {
    u64 rec = node_off + l0 * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_IMPLIES || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    return sc_match_not(prob_ptr, node_off, l1, sc_rd32(prob_ptr, rec + 4ULL));
  }
  return 0ULL;
}

u64 sc_check_tseitin_3lit(u64 prob_ptr, u64 node_off, u64 pool_off,
                          u64 opc, u64 l0, u64 l1_l2_packed) {
  u64 l1 = l1_l2_packed & 0xFFFFFFFFULL;
  u64 l2 = l1_l2_packed >> 32ULL;
  if (opc == SC_STEP_CNF_AND_NEG) {
    u64 rec = node_off + l0 * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_AND || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 p = sc_rd32(prob_ptr, rec);
    u64 q = sc_rd32(prob_ptr, rec + 4ULL);
    return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL &&
            sc_match_not(prob_ptr, node_off, l2, q) == 1ULL) ? 1ULL : 0ULL;
  }
  if (opc == SC_STEP_CNF_OR_POS) {
    u64 o = sc_unwrap_not(prob_ptr, node_off, l0);
    if (o == SC_NONE_ID) { return 0ULL; }
    u64 rec = node_off + o * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_OR || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    return (sc_rd32(prob_ptr, rec) == l1 && sc_rd32(prob_ptr, rec + 4ULL) == l2) ? 1ULL : 0ULL;
  }
  if (opc == SC_STEP_CNF_IMP_POS) {
    u64 f = sc_unwrap_not(prob_ptr, node_off, l0);
    if (f == SC_NONE_ID) { return 0ULL; }
    u64 rec = node_off + f * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_IMPLIES || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 p = sc_rd32(prob_ptr, rec);
    u64 q = sc_rd32(prob_ptr, rec + 4ULL);
    return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL && l2 == q) ? 1ULL : 0ULL;
  }
  if (opc >= SC_STEP_CNF_EQV_POS1 && opc <= SC_STEP_CNF_EQV_NEG2) {
    u64 is_pos = (opc <= SC_STEP_CNF_EQV_POS2) ? 1ULL : 0ULL;
    u64 f = (is_pos == 1ULL) ? sc_unwrap_not(prob_ptr, node_off, l0) : l0;
    if (f == SC_NONE_ID) { return 0ULL; }
    u64 rec = node_off + f * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_EQ || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 p = sc_rd32(prob_ptr, rec);
    u64 q = sc_rd32(prob_ptr, rec + 4ULL);
    u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
    u64 psid = sc_rd32(prob_ptr, node_off + p * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + psid * 16ULL + 4ULL) != SC_SORT_BOOL) { return 0ULL; }
    if (opc == SC_STEP_CNF_EQV_POS1) {
      return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL && l2 == q) ? 1ULL : 0ULL;
    }
    if (opc == SC_STEP_CNF_EQV_POS2) {
      return (l1 == p && sc_match_not(prob_ptr, node_off, l2, q) == 1ULL) ? 1ULL : 0ULL;
    }
    if (opc == SC_STEP_CNF_EQV_NEG1) {
      return (l1 == p && l2 == q) ? 1ULL : 0ULL;
    }
    return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL &&
            sc_match_not(prob_ptr, node_off, l2, q) == 1ULL) ? 1ULL : 0ULL;
  }
  if (opc >= SC_STEP_CNF_XOR_POS1 && opc <= SC_STEP_CNF_XOR_NEG2) {
    u64 is_pos = (opc <= SC_STEP_CNF_XOR_POS2) ? 1ULL : 0ULL;
    u64 f = (is_pos == 1ULL) ? sc_unwrap_not(prob_ptr, node_off, l0) : l0;
    if (f == SC_NONE_ID) { return 0ULL; }
    u64 rec = node_off + f * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_XOR || (w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 p = sc_rd32(prob_ptr, rec);
    u64 q = sc_rd32(prob_ptr, rec + 4ULL);
    if (opc == SC_STEP_CNF_XOR_POS1) { return (l1 == p && l2 == q) ? 1ULL : 0ULL; }
    if (opc == SC_STEP_CNF_XOR_POS2) {
      return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL &&
              sc_match_not(prob_ptr, node_off, l2, q) == 1ULL) ? 1ULL : 0ULL;
    }
    if (opc == SC_STEP_CNF_XOR_NEG1) {
      return (sc_match_not(prob_ptr, node_off, l1, p) == 1ULL && l2 == q) ? 1ULL : 0ULL;
    }
    return (l1 == p && sc_match_not(prob_ptr, node_off, l2, q) == 1ULL) ? 1ULL : 0ULL;
  }
  if (opc >= SC_STEP_CNF_ITE_POS1 && opc <= SC_STEP_CNF_ITE_NEG3) {
    u64 is_pos = (opc <= SC_STEP_CNF_ITE_POS3) ? 1ULL : 0ULL;
    u64 f = (is_pos == 1ULL) ? sc_unwrap_not(prob_ptr, node_off, l0) : l0;
    if (f == SC_NONE_ID) { return 0ULL; }
    u64 rec = node_off + f * 16ULL;
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    if ((w2 & 0xFFFFULL) != SC_OP_ITE || (w2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
    if (sc_rd32(prob_ptr, rec + 4ULL) != 3ULL) { return 0ULL; }
    u64 po = sc_rd32(prob_ptr, rec);
    u64 c = sc_rd32(prob_ptr, pool_off + po * 4ULL);
    u64 t = sc_rd32(prob_ptr, pool_off + (po + 1ULL) * 4ULL);
    u64 e = sc_rd32(prob_ptr, pool_off + (po + 2ULL) * 4ULL);
    if (opc == SC_STEP_CNF_ITE_POS1) {
      return (sc_match_not(prob_ptr, node_off, l1, c) == 1ULL && l2 == t) ? 1ULL : 0ULL;
    }
    if (opc == SC_STEP_CNF_ITE_POS2) { return (l1 == c && l2 == e) ? 1ULL : 0ULL; }
    if (opc == SC_STEP_CNF_ITE_POS3) { return (l1 == t && l2 == e) ? 1ULL : 0ULL; }
    if (opc == SC_STEP_CNF_ITE_NEG1) {
      return (sc_match_not(prob_ptr, node_off, l1, c) == 1ULL &&
              sc_match_not(prob_ptr, node_off, l2, t) == 1ULL) ? 1ULL : 0ULL;
    }
    if (opc == SC_STEP_CNF_ITE_NEG2) {
      return (l1 == c && sc_match_not(prob_ptr, node_off, l2, e) == 1ULL) ? 1ULL : 0ULL;
    }
    return (sc_match_not(prob_ptr, node_off, l1, t) == 1ULL &&
            sc_match_not(prob_ptr, node_off, l2, e) == 1ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 sc_check_tseitin_nary(u64 prob_ptr, u64 node_off, u64 pool_off,
                          u64 opc, u64 concl) {
  u64 crec = node_off + concl * 16ULL;
  u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
  if ((cw2 & 0xFFFFULL) != SC_OP_OR || (cw2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
  u64 cpo = sc_rd32(prob_ptr, crec);
  u64 clen = sc_rd32(prob_ptr, crec + 4ULL);
  if (clen < 2ULL) { return 0ULL; }
  u64 l0 = sc_rd32(prob_ptr, pool_off + cpo * 4ULL);
  if (opc == SC_STEP_CNF_AND_NEG) {
    u64 arec = node_off + l0 * 16ULL;
    u64 aw2 = sc_rd32(prob_ptr, arec + 8ULL);
    if ((aw2 & 0xFFFFULL) != SC_OP_AND || (aw2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
    u64 apo = sc_rd32(prob_ptr, arec);
    u64 alen = sc_rd32(prob_ptr, arec + 4ULL);
    if (clen != alen + 1ULL) { return 0ULL; }
    u64 k = 0ULL;
    while (k < alen) {
      u64 pk = sc_rd32(prob_ptr, pool_off + (apo + k) * 4ULL);
      u64 lk = sc_rd32(prob_ptr, pool_off + (cpo + 1ULL + k) * 4ULL);
      if (sc_match_not(prob_ptr, node_off, lk, pk) == 0ULL) { return 0ULL; }
      k = k + 1ULL;
    }
    return 1ULL;
  }
  if (opc == SC_STEP_CNF_OR_POS) {
    u64 o = sc_unwrap_not(prob_ptr, node_off, l0);
    if (o == SC_NONE_ID) { return 0ULL; }
    u64 orec = node_off + o * 16ULL;
    u64 ow2 = sc_rd32(prob_ptr, orec + 8ULL);
    if ((ow2 & 0xFFFFULL) != SC_OP_OR || (ow2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
    u64 opo = sc_rd32(prob_ptr, orec);
    u64 olen = sc_rd32(prob_ptr, orec + 4ULL);
    if (clen != olen + 1ULL) { return 0ULL; }
    u64 k = 0ULL;
    while (k < olen) {
      u64 pk = sc_rd32(prob_ptr, pool_off + (opo + k) * 4ULL);
      u64 lk = sc_rd32(prob_ptr, pool_off + (cpo + 1ULL + k) * 4ULL);
      if (lk != pk) { return 0ULL; }
      k = k + 1ULL;
    }
    return 1ULL;
  }
  return 0ULL;
}

u64 sc_check_tseitin(u64 state_ptr, u64 step_idx) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_words = sc_rd32(cert_ptr, 32ULL);
  u64 soff = sc_find_step_off(cert_ptr, step_off, step_words, step_idx);
  if (soff == 0ULL) { return 0ULL; }
  u64 w0 = sc_rd32(cert_ptr, soff);
  u64 opc = w0 & 0xFFFFULL;
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u64 na = sc_rd32(cert_ptr, soff + 12ULL);
  if (opc < SC_STEP_CNF_AND_POS || opc > SC_STEP_CNF_ITE_NEG3) { return 0ULL; }
  if (concl >= st->n_prob_nodes) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  if (opc == SC_STEP_CNF_AND_POS && na == 2ULL) {
    u64 a_tid = sc_rd32(cert_ptr, soff + (4ULL + np) * 4ULL);
    u64 c_idx = sc_rd32(cert_ptr, soff + (4ULL + np + 1ULL) * 4ULL);
    if (a_tid < st->n_prob_nodes &&
        sc_is_fact_proven(st->work_ptr + st->fact_off, step_idx, a_tid) == 1ULL) {
      u64 arec = node_off + a_tid * 16ULL;
      u64 aw2 = sc_rd32(prob_ptr, arec + 8ULL);
      if ((aw2 & 0xFFFFULL) == SC_OP_AND) {
        u64 aar = aw2 >> 16ULL;
        if (aar == SC_AR_INLINE2) {
          u64 ch = (c_idx == 0ULL) ? sc_rd32(prob_ptr, arec) : sc_rd32(prob_ptr, arec + 4ULL);
          if (c_idx < 2ULL && ch == concl) { return 1ULL; }
        } else if (aar == SC_AR_POOLED) {
          u64 apo = sc_rd32(prob_ptr, arec);
          u64 alen = sc_rd32(prob_ptr, arec + 4ULL);
          if (c_idx < alen && sc_rd32(prob_ptr, pool_off + (apo + c_idx) * 4ULL) == concl) {
            return 1ULL;
          }
        }
      }
    }
  }
  u64 crec = node_off + concl * 16ULL;
  u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
  if ((cw2 & 0xFFFFULL) != SC_OP_OR) { return 0ULL; }
  u64 car = cw2 >> 16ULL;
  if (car == SC_AR_INLINE2) {
    u64 l0 = sc_rd32(prob_ptr, crec);
    u64 l1 = sc_rd32(prob_ptr, crec + 4ULL);
    if (sc_check_tseitin_2lit(prob_ptr, node_off, pool_off, opc, l0, l1) == 1ULL) {
      return 1ULL;
    }
    u64 rrec = node_off + l1 * 16ULL;
    u64 rw2 = sc_rd32(prob_ptr, rrec + 8ULL);
    if ((rw2 & 0xFFFFULL) == SC_OP_OR && (rw2 >> 16ULL) == SC_AR_INLINE2) {
      u64 r0 = sc_rd32(prob_ptr, rrec);
      u64 r1 = sc_rd32(prob_ptr, rrec + 4ULL);
      if (sc_check_tseitin_3lit(prob_ptr, node_off, pool_off, opc,
                                l0, r0 | (r1 << 32ULL)) == 1ULL) {
        return 1ULL;
      }
    }
    return 0ULL;
  }
  if (car == SC_AR_POOLED) {
    u64 cpo = sc_rd32(prob_ptr, crec);
    u64 clen = sc_rd32(prob_ptr, crec + 4ULL);
    if (clen == 2ULL) {
      u64 l0 = sc_rd32(prob_ptr, pool_off + cpo * 4ULL);
      u64 l1 = sc_rd32(prob_ptr, pool_off + (cpo + 1ULL) * 4ULL);
      return sc_check_tseitin_2lit(prob_ptr, node_off, pool_off, opc, l0, l1);
    }
    if (clen == 3ULL) {
      u64 l0 = sc_rd32(prob_ptr, pool_off + cpo * 4ULL);
      u64 l1 = sc_rd32(prob_ptr, pool_off + (cpo + 1ULL) * 4ULL);
      u64 l2 = sc_rd32(prob_ptr, pool_off + (cpo + 2ULL) * 4ULL);
      if (sc_check_tseitin_3lit(prob_ptr, node_off, pool_off, opc,
                                l0, l1 | (l2 << 32ULL)) == 1ULL) {
        return 1ULL;
      }
    }
    return sc_check_tseitin_nary(prob_ptr, node_off, pool_off, opc, concl);
  }
  return 0ULL;
}

u64 sc_dt_find_ctor(u64 prob_ptr, u64 dt_off, u64 n_dt, u64 sort_id, u64 ctor_sym) {
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u64 dsid = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    pos = pos + 2ULL;
    u64 c = 0ULL;
    while (c < nc) {
      u64 csym = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
      u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      if (dsid == sort_id && csym == ctor_sym) {
        return pos + 2ULL;
      }
      pos = pos + 2ULL + ns;
      c = c + 1ULL;
    }
  }
  return 0ULL;
}

u64 sc_dt_find_pair(u64 prob_ptr, u64 dt_off, u64 n_dt,
                    u64 sort_id, u64 c1, u64 c2) {
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u64 dsid = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    pos = pos + 2ULL;
    u64 f1 = 0ULL;
    u64 f2 = 0ULL;
    u64 c = 0ULL;
    while (c < nc) {
      u64 csym = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
      u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      if (dsid == sort_id) {
        if (csym == c1) { f1 = 1ULL; }
        if (csym == c2) { f2 = 1ULL; }
      }
      pos = pos + 2ULL + ns;
      c = c + 1ULL;
    }
    if (f1 == 1ULL && f2 == 1ULL) { return 1ULL; }
  }
  return 0ULL;
}

u64 sc_dt_term_ctor(u64 prob_ptr, u64 node_off, u64 pool_off, u64 tid) {
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (ar == SC_AR_SYMREF && op == SC_OP_SYMREF) {
    u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
    u64 sw1 = sc_rd32(prob_ptr, sym_off + a0 * 16ULL + 4ULL);
    if ((sw1 & 0xFFULL) != SC_SYM_VAR) { return a0; }
    return SC_NONE_ID;
  }
  if (ar == SC_AR_SYMAPP && op == SC_OP_SYMAPP && a1 >= 1ULL) {
    return sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
  }
  return SC_NONE_ID;
}

u64 sc_check_dt_split(u64 prob_ptr, u64 dt_off, u64 n_dt,
                      u64 node_off, u64 pool_off, u64 concl) {
  u64 crec = node_off + concl * 16ULL;
  u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
  if ((cw2 & 0xFFFFULL) != SC_OP_OR || (cw2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
  u64 cpo = sc_rd32(prob_ptr, crec);
  u64 clen = sc_rd32(prob_ptr, crec + 4ULL);
  if (clen == 0ULL) { return 0ULL; }
  u64 t0 = sc_rd32(prob_ptr, pool_off + cpo * 4ULL);
  u64 t0rec = node_off + t0 * 16ULL;
  u64 t0w2 = sc_rd32(prob_ptr, t0rec + 8ULL);
  if ((t0w2 & 0xFFFFULL) != SC_OP_DT_TESTER || (t0w2 >> 16ULL) != SC_AR_INLINE1) {
    return 0ULL;
  }
  u64 x_tid = sc_rd32(prob_ptr, t0rec);
  u64 x_sid = sc_rd32(prob_ptr, node_off + x_tid * 16ULL + 12ULL);
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u64 dsid = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    pos = pos + 2ULL;
    if (dsid == x_sid && nc == clen) {
      u64 ok = 1ULL;
      u64 c = 0ULL;
      while (c < nc) {
        u64 csym = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
        u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
        u64 lc = sc_rd32(prob_ptr, pool_off + (cpo + c) * 4ULL);
        u64 lrec = node_off + lc * 16ULL;
        u64 lw2 = sc_rd32(prob_ptr, lrec + 8ULL);
        if ((lw2 & 0xFFFFULL) != SC_OP_DT_TESTER || (lw2 >> 16ULL) != SC_AR_INLINE1 ||
            sc_rd32(prob_ptr, lrec) != x_tid || sc_rd32(prob_ptr, lrec + 4ULL) != csym) {
          ok = 0ULL;
        }
        pos = pos + 2ULL + ns;
        c = c + 1ULL;
      }
      if (ok == 1ULL) { return 1ULL; }
    } else {
      u64 c = 0ULL;
      while (c < nc) {
        u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
        pos = pos + 2ULL + ns;
        c = c + 1ULL;
      }
    }
  }
  return 0ULL;
}

u64 sc_check_dt_core(u64 prob_ptr, u64 node_off, u64 pool_off,
                     u64 dt_off, u64 opc, u64 concl) {
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  if (opc == SC_STEP_DT_CLASH) {
    u64 eq_tid = sc_unwrap_not(prob_ptr, node_off, concl);
    if (eq_tid == SC_NONE_ID) { return 0ULL; }
    u64 erec = node_off + eq_tid * 16ULL;
    u64 ew2 = sc_rd32(prob_ptr, erec + 8ULL);
    if ((ew2 & 0xFFFFULL) != SC_OP_EQ || (ew2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 t1 = sc_rd32(prob_ptr, erec);
    u64 t2 = sc_rd32(prob_ptr, erec + 4ULL);
    u64 sid = sc_rd32(prob_ptr, node_off + t1 * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 c1 = sc_dt_term_ctor(prob_ptr, node_off, pool_off, t1);
    u64 c2 = sc_dt_term_ctor(prob_ptr, node_off, pool_off, t2);
    if (c1 == SC_NONE_ID || c2 == SC_NONE_ID || c1 == c2) { return 0ULL; }
    return sc_dt_find_pair(prob_ptr, dt_off, n_dt, sid, c1, c2);
  }
  if (opc == SC_STEP_DT_INJECTIVE) {
    u64 crec = node_off + concl * 16ULL;
    u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
    if ((cw2 & 0xFFFFULL) != SC_OP_OR || (cw2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 eq_top = sc_unwrap_not(prob_ptr, node_off, sc_rd32(prob_ptr, crec));
    u64 eq_arg = sc_rd32(prob_ptr, crec + 4ULL);
    if (eq_top == SC_NONE_ID) { return 0ULL; }
    u64 tr = node_off + eq_top * 16ULL;
    u64 ar = node_off + eq_arg * 16ULL;
    u64 tw2 = sc_rd32(prob_ptr, tr + 8ULL);
    u64 aw2 = sc_rd32(prob_ptr, ar + 8ULL);
    if ((tw2 & 0xFFFFULL) != SC_OP_EQ || (tw2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    if ((aw2 & 0xFFFFULL) != SC_OP_EQ || (aw2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 t1 = sc_rd32(prob_ptr, tr);
    u64 t2 = sc_rd32(prob_ptr, tr + 4ULL);
    u64 a1 = sc_rd32(prob_ptr, ar);
    u64 a2 = sc_rd32(prob_ptr, ar + 4ULL);
    u64 sid = sc_rd32(prob_ptr, node_off + t1 * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 r1 = node_off + t1 * 16ULL;
    u64 r2 = node_off + t2 * 16ULL;
    u64 w1 = sc_rd32(prob_ptr, r1 + 8ULL);
    u64 w2 = sc_rd32(prob_ptr, r2 + 8ULL);
    if ((w1 & 0xFFFFULL) != SC_OP_SYMAPP || (w1 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
    if ((w2 & 0xFFFFULL) != SC_OP_SYMAPP || (w2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
    u64 p1 = sc_rd32(prob_ptr, r1);
    u64 n1 = sc_rd32(prob_ptr, r1 + 4ULL);
    u64 p2 = sc_rd32(prob_ptr, r2);
    u64 n2 = sc_rd32(prob_ptr, r2 + 4ULL);
    if (n1 != n2 || n1 < 2ULL) { return 0ULL; }
    u64 csym = sc_rd32(prob_ptr, pool_off + p1 * 4ULL);
    if (csym != sc_rd32(prob_ptr, pool_off + p2 * 4ULL)) { return 0ULL; }
    if (sc_dt_find_ctor(prob_ptr, dt_off, n_dt, sid, csym) == 0ULL) { return 0ULL; }
    u64 k = 1ULL;
    while (k < n1) {
      if (sc_rd32(prob_ptr, pool_off + (p1 + k) * 4ULL) == a1 &&
          sc_rd32(prob_ptr, pool_off + (p2 + k) * 4ULL) == a2) {
        return 1ULL;
      }
      k = k + 1ULL;
    }
    return 0ULL;
  }
  if (opc == SC_STEP_DT_COLLAPSE_SEL) {
    u64 erec = node_off + concl * 16ULL;
    u64 ew2 = sc_rd32(prob_ptr, erec + 8ULL);
    if ((ew2 & 0xFFFFULL) != SC_OP_EQ || (ew2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 lhs = sc_rd32(prob_ptr, erec);
    u64 rhs = sc_rd32(prob_ptr, erec + 4ULL);
    u64 lrec = node_off + lhs * 16ULL;
    u64 lw2 = sc_rd32(prob_ptr, lrec + 8ULL);
    if ((lw2 & 0xFFFFULL) != SC_OP_SYMAPP || (lw2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
    if (sc_rd32(prob_ptr, lrec + 4ULL) != 2ULL) { return 0ULL; }
    u64 lpo = sc_rd32(prob_ptr, lrec);
    u64 sel_sym = sc_rd32(prob_ptr, pool_off + lpo * 4ULL);
    u64 app_tid = sc_rd32(prob_ptr, pool_off + (lpo + 1ULL) * 4ULL);
    u64 arec = node_off + app_tid * 16ULL;
    u64 aw2 = sc_rd32(prob_ptr, arec + 8ULL);
    if ((aw2 & 0xFFFFULL) != SC_OP_SYMAPP || (aw2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
    u64 apo = sc_rd32(prob_ptr, arec);
    u64 alen = sc_rd32(prob_ptr, arec + 4ULL);
    if (alen < 2ULL) { return 0ULL; }
    u64 csym = sc_rd32(prob_ptr, pool_off + apo * 4ULL);
    u64 sid = sc_rd32(prob_ptr, arec + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 sel_pos = sc_dt_find_ctor(prob_ptr, dt_off, n_dt, sid, csym);
    if (sel_pos == 0ULL) { return 0ULL; }
    u64 ns = sc_rd32(prob_ptr, dt_off + (sel_pos - 1ULL) * 4ULL);
    u64 j = 0ULL;
    while (j < ns && j + 1ULL < alen) {
      if (sc_rd32(prob_ptr, dt_off + (sel_pos + j) * 4ULL) == sel_sym &&
          sc_rd32(prob_ptr, pool_off + (apo + 1ULL + j) * 4ULL) == rhs) {
        return 1ULL;
      }
      j = j + 1ULL;
    }
    return 0ULL;
  }
  if (opc == SC_STEP_DT_COLLAPSE_TEST) {
    u64 inner = sc_unwrap_not(prob_ptr, node_off, concl);
    u64 is_neg = (inner != SC_NONE_ID) ? 1ULL : 0ULL;
    u64 test_tid = (is_neg == 1ULL) ? inner : concl;
    u64 trec = node_off + test_tid * 16ULL;
    u64 tw2 = sc_rd32(prob_ptr, trec + 8ULL);
    if ((tw2 & 0xFFFFULL) != SC_OP_DT_TESTER || (tw2 >> 16ULL) != SC_AR_INLINE1) { return 0ULL; }
    u64 arg_tid = sc_rd32(prob_ptr, trec);
    u64 want_c = sc_rd32(prob_ptr, trec + 4ULL);
    u64 sid = sc_rd32(prob_ptr, node_off + arg_tid * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 got_c = sc_dt_term_ctor(prob_ptr, node_off, pool_off, arg_tid);
    if (got_c == SC_NONE_ID) { return 0ULL; }
    if (is_neg == 0ULL) { return (want_c == got_c) ? 1ULL : 0ULL; }
    if (want_c == got_c) { return 0ULL; }
    return sc_dt_find_pair(prob_ptr, dt_off, n_dt, sid, want_c, got_c);
  }
  return 0ULL;
}

u64 sc_check_dt_cycle(u64 prob_ptr, u64 cert_ptr, u64 soff, u64 dt_off, u64 concl) {
  u64 eq_tid = sc_unwrap_not(prob_ptr, sc_prob_section_off(prob_ptr, 2ULL), concl);
  if (eq_tid == SC_NONE_ID) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  u64 erec = node_off + eq_tid * 16ULL;
  u64 ew2 = sc_rd32(prob_ptr, erec + 8ULL);
  if ((ew2 & 0xFFFFULL) != SC_OP_EQ || (ew2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  u64 x_tid = sc_rd32(prob_ptr, erec);
  u64 y_tid = sc_rd32(prob_ptr, erec + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u64 na = sc_rd32(cert_ptr, soff + 12ULL);
  if (na < 2ULL) { return 0ULL; }
  u64 args_off = soff + (4ULL + np) * 4ULL;
  if (sc_rd32(cert_ptr, args_off) != x_tid) { return 0ULL; }
  if (sc_rd32(cert_ptr, args_off + (na - 1ULL) * 4ULL) != y_tid) { return 0ULL; }
  u64 r = 0ULL;
  while (r + 1ULL < na) {
    u64 sub_tid = sc_rd32(cert_ptr, args_off + r * 4ULL);
    u64 par_tid = sc_rd32(cert_ptr, args_off + (r + 1ULL) * 4ULL);
    if (sub_tid >= n_nodes || par_tid >= n_nodes) { return 0ULL; }
    u64 s_sid = sc_rd32(prob_ptr, node_off + sub_tid * 16ULL + 12ULL);
    u64 p_sid = sc_rd32(prob_ptr, node_off + par_tid * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + s_sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    if (sc_rd32(prob_ptr, sort_off + p_sid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 prec = node_off + par_tid * 16ULL;
    u64 pw2 = sc_rd32(prob_ptr, prec + 8ULL);
    if ((pw2 & 0xFFFFULL) != SC_OP_SYMAPP || (pw2 >> 16ULL) != SC_AR_SYMAPP) { return 0ULL; }
    u64 ppo = sc_rd32(prob_ptr, prec);
    u64 plen = sc_rd32(prob_ptr, prec + 4ULL);
    if (plen < 2ULL) { return 0ULL; }
    u64 csym = sc_rd32(prob_ptr, pool_off + ppo * 4ULL);
    if (sc_dt_find_ctor(prob_ptr, dt_off, n_dt, p_sid, csym) == 0ULL) { return 0ULL; }
    u64 found = 0ULL;
    u64 k = 1ULL;
    while (k < plen) {
      if (sc_rd32(prob_ptr, pool_off + (ppo + k) * 4ULL) == sub_tid) { found = 1ULL; }
      k = k + 1ULL;
    }
    if (found == 0ULL) { return 0ULL; }
    r = r + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_subst_iter(u64 state_ptr, u64 body_tid, u64 inst_tid,
                        u64 bpo, u64 nv, u64 targs_off) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  if (st->sub_work_len < 64ULL) { return 0ULL; }
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 k = 0ULL;
  while (k < nv) {
    u64 vtid = sc_rd32(prob_ptr, pool_off + (bpo + k) * 4ULL);
    u64 vk = sc_rd32(prob_ptr, node_off + vtid * 16ULL);
    u64 tk = sc_rd32(cert_ptr, targs_off + k * 4ULL);
    if (tk >= st->n_prob_nodes) { return 0ULL; }
    u64 vret = sc_rd32(prob_ptr, sym_off + vk * 16ULL + 8ULL);
    u64 tsid = sc_rd32(prob_ptr, node_off + tk * 16ULL + 12ULL);
    if (tsid != vret) { return 0ULL; }
    u64 j = 0ULL;
    while (j < k) {
      u64 jtid = sc_rd32(prob_ptr, pool_off + (bpo + j) * 4ULL);
      if (sc_rd32(prob_ptr, node_off + jtid * 16ULL) == vk) { return 0ULL; }
      j = j + 1ULL;
    }
    k = k + 1ULL;
  }
  u64 cap = st->sub_work_len >> 3ULL;
  if (cap > 2048ULL) { cap = 2048ULL; }
  u32 *stk = (u32 *)(st->work_ptr + st->sub_work_off);
  stk[0] = (u32)body_tid;
  stk[1] = (u32)inst_tid;
  u64 sp = 1ULL;
  u64 budget = 4096ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u64 u = (u64)stk[sp * 2ULL];
    u64 w = (u64)stk[sp * 2ULL + 1ULL];
    u64 urec = node_off + u * 16ULL;
    u64 uw2 = sc_rd32(prob_ptr, urec + 8ULL);
    u64 uop = uw2 & 0xFFFFULL;
    u64 uar = uw2 >> 16ULL;
    if (uar == SC_AR_SYMREF && uop == SC_OP_SYMREF) {
      u64 usym = sc_rd32(prob_ptr, urec);
      u64 skind = sc_rd32(prob_ptr, sym_off + usym * 16ULL + 4ULL) & 0xFFULL;
      if (skind == SC_SYM_VAR) {
        u64 found = 0ULL;
        u64 idx = 0ULL;
        while (idx < nv) {
          u64 btid = sc_rd32(prob_ptr, pool_off + (bpo + idx) * 4ULL);
          if (sc_rd32(prob_ptr, node_off + btid * 16ULL) == usym) {
            u64 want = sc_rd32(cert_ptr, targs_off + idx * 4ULL);
            if (w != want) { return 0ULL; }
            found = 1ULL;
          }
          idx = idx + 1ULL;
        }
        if (found == 0ULL && u != w) { return 0ULL; }
      } else {
        if (u != w) { return 0ULL; }
      }
    } else if (uar == SC_AR_INLINE0 || uar == SC_AR_LITERAL) {
      if (u != w) { return 0ULL; }
    } else {
      u64 wrec = node_off + w * 16ULL;
      u64 ww2 = sc_rd32(prob_ptr, wrec + 8ULL);
      if (ww2 != uw2) { return 0ULL; }
      if (sc_rd32(prob_ptr, wrec + 12ULL) != sc_rd32(prob_ptr, urec + 12ULL)) { return 0ULL; }
      if (uar == SC_AR_INLINE1) {
        if (sc_rd32(prob_ptr, urec + 4ULL) != sc_rd32(prob_ptr, wrec + 4ULL)) { return 0ULL; }
        if (sp >= cap) { return 0ULL; }
        stk[sp * 2ULL] = (u32)sc_rd32(prob_ptr, urec);
        stk[sp * 2ULL + 1ULL] = (u32)sc_rd32(prob_ptr, wrec);
        sp = sp + 1ULL;
      } else if (uar == SC_AR_INLINE2) {
        if (sp + 2ULL > cap) { return 0ULL; }
        stk[sp * 2ULL] = (u32)sc_rd32(prob_ptr, urec);
        stk[sp * 2ULL + 1ULL] = (u32)sc_rd32(prob_ptr, wrec);
        stk[(sp + 1ULL) * 2ULL] = (u32)sc_rd32(prob_ptr, urec + 4ULL);
        stk[(sp + 1ULL) * 2ULL + 1ULL] = (u32)sc_rd32(prob_ptr, wrec + 4ULL);
        sp = sp + 2ULL;
      } else if (uar == SC_AR_SYMAPP) {
        u64 upo = sc_rd32(prob_ptr, urec);
        u64 ulen = sc_rd32(prob_ptr, urec + 4ULL);
        u64 wpo = sc_rd32(prob_ptr, wrec);
        u64 wlen = sc_rd32(prob_ptr, wrec + 4ULL);
        if (ulen != wlen || ulen < 1ULL) { return 0ULL; }
        if (sc_rd32(prob_ptr, pool_off + upo * 4ULL) !=
            sc_rd32(prob_ptr, pool_off + wpo * 4ULL)) {
          return 0ULL;
        }
        u64 ci = 1ULL;
        while (ci < ulen) {
          if (sp >= cap) { return 0ULL; }
          stk[sp * 2ULL] = (u32)sc_rd32(prob_ptr, pool_off + (upo + ci) * 4ULL);
          stk[sp * 2ULL + 1ULL] = (u32)sc_rd32(prob_ptr, pool_off + (wpo + ci) * 4ULL);
          sp = sp + 1ULL;
          ci = ci + 1ULL;
        }
      } else if (uar == SC_AR_POOLED && uop != SC_OP_FORALL && uop != SC_OP_EXISTS) {
        u64 upo = sc_rd32(prob_ptr, urec);
        u64 ulen = sc_rd32(prob_ptr, urec + 4ULL);
        u64 wpo = sc_rd32(prob_ptr, wrec);
        u64 wlen = sc_rd32(prob_ptr, wrec + 4ULL);
        if (ulen != wlen) { return 0ULL; }
        u64 ci = 0ULL;
        while (ci < ulen) {
          if (sp >= cap) { return 0ULL; }
          stk[sp * 2ULL] = (u32)sc_rd32(prob_ptr, pool_off + (upo + ci) * 4ULL);
          stk[sp * 2ULL + 1ULL] = (u32)sc_rd32(prob_ptr, pool_off + (wpo + ci) * 4ULL);
          sp = sp + 1ULL;
          ci = ci + 1ULL;
        }
      } else {
        return 0ULL;
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}

u64 sc_check_dt_quant(u64 state_ptr, u64 step_idx) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_words = sc_rd32(cert_ptr, 32ULL);
  u64 soff = sc_find_step_off(cert_ptr, step_off, step_words, step_idx);
  if (soff == 0ULL) { return 0ULL; }
  u64 opc = sc_rd32(cert_ptr, soff) & 0xFFFFULL;
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u64 na = sc_rd32(cert_ptr, soff + 12ULL);
  if (concl >= st->n_prob_nodes) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 dt_off = sc_prob_section_off(prob_ptr, 7ULL);
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  if (opc == SC_STEP_DT_SPLIT || opc == SC_STEP_DT_TESTER_SPLIT) {
    return sc_check_dt_split(prob_ptr, dt_off, n_dt, node_off, pool_off, concl);
  }
  if (opc == SC_STEP_DT_CLASH || opc == SC_STEP_DT_INJECTIVE ||
      opc == SC_STEP_DT_COLLAPSE_SEL || opc == SC_STEP_DT_COLLAPSE_TEST) {
    return sc_check_dt_core(prob_ptr, node_off, pool_off, dt_off, opc, concl);
  }
  if (opc == SC_STEP_DT_CYCLE) {
    return sc_check_dt_cycle(prob_ptr, cert_ptr, soff, dt_off, concl);
  }
  if (opc == SC_STEP_INSTANTIATE) {
    if (na < 1ULL) { return 0ULL; }
    u64 crec = node_off + concl * 16ULL;
    u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
    if ((cw2 & 0xFFFFULL) != SC_OP_OR || (cw2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 q_tid = sc_unwrap_not(prob_ptr, node_off, sc_rd32(prob_ptr, crec));
    u64 inst_tid = sc_rd32(prob_ptr, crec + 4ULL);
    u64 args_off = soff + (4ULL + np) * 4ULL;
    if (q_tid == SC_NONE_ID || q_tid != sc_rd32(cert_ptr, args_off)) { return 0ULL; }
    u64 qrec = node_off + q_tid * 16ULL;
    u64 qw2 = sc_rd32(prob_ptr, qrec + 8ULL);
    if ((qw2 & 0xFFFFULL) != SC_OP_FORALL || (qw2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
    u64 qpo = sc_rd32(prob_ptr, qrec);
    u64 qlen = sc_rd32(prob_ptr, qrec + 4ULL);
    if (qlen != na) { return 0ULL; }
    u64 nv = qlen - 1ULL;
    u64 body_tid = sc_rd32(prob_ptr, pool_off + (qpo + nv) * 4ULL);
    return sc_check_subst_iter(state_ptr, body_tid, inst_tid, qpo, nv, args_off + 4ULL);
  }
  if (opc == SC_STEP_SKOLEMIZE || opc == SC_STEP_SKOLEM_INTRO) {
    if (na < 1ULL) { return 0ULL; }
    u64 crec = node_off + concl * 16ULL;
    u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
    if ((cw2 & 0xFFFFULL) != SC_OP_OR || (cw2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
    u64 inst_tid = sc_unwrap_not(prob_ptr, node_off, sc_rd32(prob_ptr, crec));
    u64 q_tid = sc_rd32(prob_ptr, crec + 4ULL);
    u64 args_off = soff + (4ULL + np) * 4ULL;
    if (inst_tid == SC_NONE_ID || q_tid != sc_rd32(cert_ptr, args_off)) { return 0ULL; }
    u64 qrec = node_off + q_tid * 16ULL;
    u64 qw2 = sc_rd32(prob_ptr, qrec + 8ULL);
    if ((qw2 & 0xFFFFULL) != SC_OP_EXISTS || (qw2 >> 16ULL) != SC_AR_POOLED) { return 0ULL; }
    u64 qpo = sc_rd32(prob_ptr, qrec);
    u64 qlen = sc_rd32(prob_ptr, qrec + 4ULL);
    if (qlen != na) { return 0ULL; }
    u64 nv = qlen - 1ULL;
    u64 body_tid = sc_rd32(prob_ptr, pool_off + (qpo + nv) * 4ULL);
    return sc_check_subst_iter(state_ptr, body_tid, inst_tid, qpo, nv, args_off + 4ULL);
  }
  return 0ULL;
}
"

end

end LeanQbe.T.Examples.Sundance.Check.Rules
