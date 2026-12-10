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
import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared UF (`CC01`), Linear Arithmetic (`LFK1`/`ORD1`), & LIA B&B Dispatchers
  (`Cpc.CheckCore.Src.SubCcLfk`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function, `0` recursion, `0` per-step
typing rescans) sub-checker dispatchers over `CpcState` and combined `PROB ‖ CERT.NODEX` /
`PROB.LIT ‖ CERT.LITX`:

- `cpc_check_sub_cc` (`0x0082`, `flags = 0`): links directly to verified `cc_solve_bytes`.
- `cpc_check_sub_lfk` (`0x0084`, `flags = 0` `LFK1` -> `lfk_check_bytes`; `flags = 1` `ORD1` ->
  `order_check_unsat_bytes` when `CPC_MODE_ALLOW_SUB_EXT` is enabled; `Real` atoms gated on
  `CPC_MODE_ALLOW_REAL`; lifted `n_vars` cap).
- `cpc_check_sub_lia_bb` (`0x0087`, `flags = 0`): iterative post-order Branch-and-Bound split-tree
  checker calling verified `lfk_check_bytes` at leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules

public section

run_cmd elabProjectC0 (postlude := true) `cpc_sub_cc_lfk "
#include \"cpc_rules_internal.h\"

extern u32 cpc_rd_u8(u64 base, u64 byte_off);
extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_rd_u64(u64 base, u64 qword_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_unwrap_not(u64 in0_ptr, u64 cert_ptr, u32 tid);
extern u64 cpc_gcd64(u64 a, u64 b);

extern u64 cc_solve_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                          u64 work_ptr, u64 work_len);
extern u64 lfk_check_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                           u64 work_ptr, u64 work_len);
extern u64 order_check_unsat_bytes(u64 prob_ptr, u64 prob_len, u64 aux_ptr, u64 aux_len,
                                   u64 work_ptr, u64 work_len);

u64 cpc_aux_rd32(u64 base, u64 byte_off) {
  u64 b0 = (u64)cpc_rd_u8(base, byte_off);
  u64 b1 = (u64)cpc_rd_u8(base, byte_off + 1ULL);
  u64 b2 = (u64)cpc_rd_u8(base, byte_off + 2ULL);
  u64 b3 = (u64)cpc_rd_u8(base, byte_off + 3ULL);
  return b0 | (b1 << 8ULL) | (b2 << 16ULL) | (b3 << 24ULL);
}

u64 cpc_aux_rd64(u64 base, u64 byte_off) {
  u64 lo = cpc_aux_rd32(base, byte_off);
  u64 hi = cpc_aux_rd32(base, byte_off + 4ULL);
  return lo | (hi << 32ULL);
}

u64 cpc_cert_aux_off(u64 cert_ptr) {
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  u64 c_step_off = c_lit_off + ((u64)ch->n_lit_x << 3ULL);
  return (c_step_off + ((u64)ch->step_words << 2ULL) + 7ULL) & ~7ULL;
}

u64 cpc_node_lit_base(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (nid < ph->n_nodes) {
    u64 p_pool_off = CPC_PROB_HDR_BYTES +
      (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
    u64 p_lit_off = (p_pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
    return in0_ptr + p_lit_off;
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  return cert_ptr + c_lit_off;
}

u32 cpc_node_lit_bound(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (nid < ph->n_nodes) {
    return ph->n_lit;
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  return ch->n_lit_x;
}

u64 cpc_sym_addr(u64 in0_ptr, u64 cert_ptr, u32 sym_id) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (sym_id < ph->n_syms) {
    return in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)sym_id) << 4ULL);
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  return cert_ptr + CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)(sym_id - ph->n_syms)) << 4ULL);
}

u64 cpc_eq_matches(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 t1, u32 t2, u32 want_op) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  if (nr->op_ar != (want_op | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  if (nr->a0 == t1 && nr->a1 == t2) {
    return 1ULL;
  }
  return (nr->a0 == t2 && nr->a1 == t1) ? 1ULL : 0ULL;
}

u64 cpc_lit_justifies_eq(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 t1, u32 t2, u32 is_diseq) {
  if (is_diseq == 0u) {
    return cpc_eq_matches(in0_ptr, cert_ptr, tid, t1, t2, CPC_OP_EQ);
  }
  if (cpc_eq_matches(in0_ptr, cert_ptr, tid, t1, t2, CPC_OP_DISTINCT) == 1ULL) {
    return 1ULL;
  }
  u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, tid);
  if (inner == CPC_NONE_ID) {
    return 0ULL;
  }
  return cpc_eq_matches(in0_ptr, cert_ptr, inner, t1, t2, CPC_OP_EQ);
}

u64 cpc_justify_eq(u64 work_ptr, u64 step_ptr, u32 t1, u32 t2, u32 is_diseq) {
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
      if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, ftid, t1, t2, is_diseq) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 want_in_concl = (is_diseq == 0u) ? 1u : 0u;
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, cur, t1, t2, want_in_concl) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, nr->a0, t1, t2, want_in_concl) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_lit_justifies_eq(in0_ptr, cert_ptr, lk, t1, t2, want_in_concl) == 1ULL) {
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

u64 cpc_check_sub_cc(u64 work_ptr, u64 step_ptr) {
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
  if (opc != CPC_STEP_SUB_CC || flags != 0u || na != 4u) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 cc_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 cc_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 map_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 n_cc = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((cc_off & 3ULL) != 0ULL || cc_off > aux_bytes || cc_len > aux_bytes - cc_off) {
    return 0ULL;
  }
  if ((cc_len & 3ULL) != 0ULL || cc_len < 24ULL) {
    return 0ULL;
  }
  if (n_cc == 0ULL || n_cc > CPC_MAX_SUB_COUNT) {
    return 0ULL;
  }
  if (map_off > aux_bytes || (n_cc << 2ULL) > aux_bytes - map_off) {
    return 0ULL;
  }
  u64 cc_ptr = aux_base + cc_off;
  u64 map_ptr = aux_base + map_off;
  if (cpc_aux_rd32(cc_ptr, 0ULL) != (u64)CPC_CC01_MAGIC ||
      cpc_aux_rd32(cc_ptr, 4ULL) != n_cc) {
    return 0ULL;
  }
  u64 n_eqs = cpc_aux_rd32(cc_ptr, 8ULL);
  u64 n_diseqs = cpc_aux_rd32(cc_ptr, 12ULL);
  u64 glhs = cpc_aux_rd32(cc_ptr, 16ULL);
  u64 grhs = cpc_aux_rd32(cc_ptr, 20ULL);
  if (n_eqs > CPC_MAX_SUB_COUNT || n_diseqs > CPC_MAX_SUB_COUNT) {
    return 0ULL;
  }
  if (cc_len != ((6ULL + (n_cc << 2ULL) + (n_eqs << 1ULL) + (n_diseqs << 1ULL)) << 2ULL)) {
    return 0ULL;
  }
  u32 want_app = CPC_OP_SYM_APP | (CPC_AR_SYM_APP << 16u);
  u64 u = 0ULL;
  while (u < n_cc) {
    u64 tid64 = cpc_aux_rd32(map_ptr, u << 2ULL);
    if (tid64 >= (u64)st->total_nodes) {
      return 0ULL;
    }
    u32 tid = (u32)tid64;
    u64 rec_w = 6ULL + (u << 2ULL);
    u64 tag = cpc_aux_rd32(cc_ptr, rec_w << 2ULL);
    u64 csym = cpc_aux_rd32(cc_ptr, (rec_w + 1ULL) << 2ULL);
    u64 ca0 = cpc_aux_rd32(cc_ptr, (rec_w + 2ULL) << 2ULL);
    u64 ca1 = cpc_aux_rd32(cc_ptr, (rec_w + 3ULL) << 2ULL);
    if (tag == 0ULL) {
      if (csym != (u64)tid) {
        return 0ULL;
      }
    } else if (tag == 1ULL) {
      if (ca0 >= u || csym >= (u64)st->total_syms) {
        return 0ULL;
      }
      const CpcSymRec *yr = (const CpcSymRec *)cpc_sym_addr(in0_ptr, cert_ptr, (u32)csym);
      if ((yr->kind_arity >> 8u) != 1u) {
        return 0ULL;
      }
      const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
      if (nr->op_ar != want_app || nr->a1 != 2u) {
        return 0ULL;
      }
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      if ((u64)cpc_rd_u32(pbase, (u64)nr->a0) != csym ||
          (u64)cpc_rd_u32(pbase, (u64)nr->a0 + 1ULL) != cpc_aux_rd32(map_ptr, ca0 << 2ULL)) {
        return 0ULL;
      }
    } else if (tag == 2ULL) {
      if (ca0 >= u || ca1 >= u || csym >= (u64)st->total_syms) {
        return 0ULL;
      }
      const CpcSymRec *yr = (const CpcSymRec *)cpc_sym_addr(in0_ptr, cert_ptr, (u32)csym);
      if ((yr->kind_arity >> 8u) != 2u) {
        return 0ULL;
      }
      const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
      if (nr->op_ar != want_app || nr->a1 != 3u) {
        return 0ULL;
      }
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      if ((u64)cpc_rd_u32(pbase, (u64)nr->a0) != csym ||
          (u64)cpc_rd_u32(pbase, (u64)nr->a0 + 1ULL) != cpc_aux_rd32(map_ptr, ca0 << 2ULL) ||
          (u64)cpc_rd_u32(pbase, (u64)nr->a0 + 2ULL) != cpc_aux_rd32(map_ptr, ca1 << 2ULL)) {
        return 0ULL;
      }
    } else {
      return 0ULL;
    }
    u = u + 1ULL;
  }
  u64 k = 0ULL;
  while (k < n_eqs) {
    u64 ew = 6ULL + (n_cc << 2ULL) + (k << 1ULL);
    u64 eu = cpc_aux_rd32(cc_ptr, ew << 2ULL);
    u64 ev = cpc_aux_rd32(cc_ptr, (ew + 1ULL) << 2ULL);
    if (eu >= n_cc || ev >= n_cc) {
      return 0ULL;
    }
    u32 tu = (u32)cpc_aux_rd32(map_ptr, eu << 2ULL);
    u32 tv = (u32)cpc_aux_rd32(map_ptr, ev << 2ULL);
    if (cpc_justify_eq(work_ptr, step_ptr, tu, tv, 0u) == 0ULL) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  if (n_diseqs > 0ULL) {
    u64 j = 0ULL;
    while (j < n_diseqs) {
      u64 dw = 6ULL + (n_cc << 2ULL) + (n_eqs << 1ULL) + (j << 1ULL);
      u64 du = cpc_aux_rd32(cc_ptr, dw << 2ULL);
      u64 dv = cpc_aux_rd32(cc_ptr, (dw + 1ULL) << 2ULL);
      if (du >= n_cc || dv >= n_cc) {
        return 0ULL;
      }
      u32 tu = (u32)cpc_aux_rd32(map_ptr, du << 2ULL);
      u32 tv = (u32)cpc_aux_rd32(map_ptr, dv << 2ULL);
      if (cpc_justify_eq(work_ptr, step_ptr, tu, tv, 1u) == 0ULL) {
        return 0ULL;
      }
      j = j + 1ULL;
    }
  } else {
    if (glhs >= n_cc || grhs >= n_cc) {
      return 0ULL;
    }
    u32 tu = (u32)cpc_aux_rd32(map_ptr, glhs << 2ULL);
    u32 tv = (u32)cpc_aux_rd32(map_ptr, grhs << 2ULL);
    if (cpc_justify_eq(work_ptr, step_ptr, tu, tv, 1u) == 0ULL) {
      return 0ULL;
    }
  }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) {
    sub_wlen = 0x40000000ULL;
  }
  return cc_solve_bytes(cc_ptr, cc_len, 0ULL, 0ULL, work_ptr + st->scratch_off, sub_wlen);
}

u64 cpc_lin_mul_i64(i64 a, i64 b) {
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

u64 cpc_lin_read_const(u64 in0_ptr, u64 cert_ptr, u32 tid, u64 arith_sort) {
  u32 cur = tid;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (arith_sort != 0ULL && ar == CPC_AR_INLINE1 && op == CPC_OP_TO_REAL) {
    cur = nr->a0;
    nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    op = nr->op_ar & 0xFFFFu;
    ar = nr->op_ar >> 16u;
  }
  if (ar != CPC_AR_LITERAL) {
    return 0ULL;
  }
  u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, cur);
  u32 n_lit = cpc_node_lit_bound(in0_ptr, cert_ptr, cur);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  if (op == CPC_OP_INT_POS && a1 == 0u && a0 <= n_lit) {
    return 1ULL | (0x10000000000000ULL << 1ULL);
  }
  if ((op == CPC_OP_INT_POS || op == CPC_OP_INT_NEG) && a1 == 1u && a0 < n_lit) {
    u64 mag = cpc_rd_u64(lit_base, (u64)a0);
    if (op == CPC_OP_INT_NEG && mag == 0ULL) {
      return 0ULL;
    }
    if (mag >= 0x10000000000000ULL) {
      return 0ULL;
    }
    return (op == CPC_OP_INT_POS)
      ? (1ULL | ((mag + 0x10000000000000ULL) << 1ULL))
      : (1ULL | ((0x10000000000000ULL - mag) << 1ULL));
  }
  if (arith_sort == 0ULL) {
    return 0ULL;
  }
  if (op == CPC_OP_REAL_LIT && a1 == 0u && a0 <= n_lit) {
    return 1ULL | (0x10000000000000ULL << 1ULL);
  }
  if (op == CPC_OP_REAL_LIT && a1 == 3u && (u64)a0 + 3ULL <= (u64)n_lit) {
    u64 hdr = cpc_rd_u64(lit_base, (u64)a0);
    u64 mag = cpc_rd_u64(lit_base, (u64)a0 + 1ULL);
    u64 den = cpc_rd_u64(lit_base, (u64)a0 + 2ULL);
    if ((hdr != 2ULL && hdr != 3ULL) || mag == 0ULL || mag >= 0x10000000000000ULL || den != 1ULL) {
      return 0ULL;
    }
    return (hdr == 2ULL)
      ? (1ULL | ((mag + 0x10000000000000ULL) << 1ULL))
      : (1ULL | ((0x10000000000000ULL - mag) << 1ULL));
  }
  return 0ULL;
}

u64 cpc_lin_scale_const(u64 in0_ptr, u64 cert_ptr, u32 tid, i64 sc, u64 arith_sort) {
  u64 cenc = cpc_lin_read_const(in0_ptr, cert_ptr, tid, arith_sort);
  if ((cenc & 1ULL) == 1ULL) {
    i64 cv = (i64)(cenc >> 1ULL) - 0x10000000000000LL;
    return cpc_lin_mul_i64(sc, cv);
  }
  if (arith_sort == 0ULL) {
    return 0ULL;
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar != CPC_AR_LITERAL || op != CPC_OP_REAL_LIT || nr->a1 != 3u) {
    return 0ULL;
  }
  u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, tid);
  u32 n_lit = cpc_node_lit_bound(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  if ((u64)a0 + 3ULL > (u64)n_lit) {
    return 0ULL;
  }
  u64 hdr = cpc_rd_u64(lit_base, (u64)a0);
  u64 mag = cpc_rd_u64(lit_base, (u64)a0 + 1ULL);
  u64 den = cpc_rd_u64(lit_base, (u64)a0 + 2ULL);
  if ((hdr != 2ULL && hdr != 3ULL) || mag == 0ULL ||
      mag >= 0x10000000000000ULL || den <= 1ULL) {
    return 0ULL;
  }
  if (sc <= -0x10000000000000LL || sc >= 0x10000000000000LL) {
    return 0ULL;
  }
  u64 abs_sc = (sc < 0LL) ? (u64)(-sc) : (u64)sc;
  if (abs_sc % den != 0ULL) {
    return 0ULL;
  }
  u64 q = abs_sc / den;
  i64 q_sc = (sc < 0LL) ? -(i64)q : (i64)q;
  i64 cv = (hdr == 2ULL) ? (i64)mag : -(i64)mag;
  return cpc_lin_mul_i64(q_sc, cv);
}

u64 cpc_lin_const_den(u64 in0_ptr, u64 cert_ptr, u32 tid) {
  if ((cpc_lin_read_const(in0_ptr, cert_ptr, tid, 1ULL) & 1ULL) == 1ULL) {
    return 1ULL;
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar != CPC_AR_LITERAL || op != CPC_OP_REAL_LIT || nr->a1 != 3u) {
    return 0ULL;
  }
  u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, tid);
  u32 n_lit = cpc_node_lit_bound(in0_ptr, cert_ptr, tid);
  if ((u64)nr->a0 + 3ULL > (u64)n_lit) {
    return 0ULL;
  }
  u64 den = cpc_rd_u64(lit_base, (u64)nr->a0 + 2ULL);
  if (den == 0ULL || den >= 0x04000000ULL) {
    return 0ULL;
  }
  return den;
}

u64 cpc_lin_expr_lcm(u64 work_ptr, u32 root_tid, u64 vmap_ptr,
                     u64 n_vars, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 work_end = work_ptr + st->work_len;
  if (scratch_ptr > work_end) {
    return 0ULL;
  }
  u64 stk_cap = (work_end - scratch_ptr) >> 4ULL;
  if (stk_cap < 4ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)scratch_ptr;
  stk[0] = (u64)root_tid;
  stk[1] = 1ULL;
  u64 sp = 1ULL;
  u64 lcm_val = 1ULL;
  u64 budget = ((u64)st->total_nodes << 3ULL) + 64ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u32 tid = (u32)stk[sp << 1ULL];
    u64 mden = stk[(sp << 1ULL) + 1ULL];
    u32 matched_var = 0u;
    u64 v = 1ULL;
    while (v < n_vars) {
      if (cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL) == (u64)tid) {
        matched_var = 1u;
        v = n_vars;
      } else {
        v = v + 1ULL;
      }
    }
    if (matched_var == 1u) {
      u64 g = cpc_gcd64(lcm_val, mden);
      u64 q = mden / g;
      if (q >= 0x04000000ULL || lcm_val * q >= 0x04000000ULL) {
        return 0ULL;
      }
      lcm_val = lcm_val * q;
    } else {
      u64 cden0 = cpc_lin_const_den(in0_ptr, cert_ptr, tid);
      if (cden0 != 0ULL) {
        if (mden * cden0 >= 0x04000000ULL) { return 0ULL; }
        u64 d = mden * cden0;
        u64 g = cpc_gcd64(lcm_val, d);
        u64 q = d / g;
        if (q >= 0x04000000ULL || lcm_val * q >= 0x04000000ULL) {
          return 0ULL;
        }
        lcm_val = lcm_val * q;
      } else {
        const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
        u32 op = nr->op_ar & 0xFFFFu;
        u32 ar = nr->op_ar >> 16u;
        if (ar == CPC_AR_INLINE1 &&
            (op == CPC_OP_TO_REAL || op == CPC_OP_REAL_NEG_OP ||
             op == CPC_OP_INT_NEG_OP)) {
          if (sp >= stk_cap) { return 0ULL; }
          stk[sp << 1ULL] = (u64)nr->a0;
          stk[(sp << 1ULL) + 1ULL] = mden;
          sp = sp + 1ULL;
        } else if (ar == CPC_AR_INLINE2 &&
                   (op == CPC_OP_REAL_ADD || op == CPC_OP_REAL_SUB ||
                    op == CPC_OP_INT_ADD || op == CPC_OP_INT_SUB)) {
          if (sp + 2ULL > stk_cap) { return 0ULL; }
          stk[sp << 1ULL] = (u64)nr->a0;
          stk[(sp << 1ULL) + 1ULL] = mden;
          stk[(sp + 1ULL) << 1ULL] = (u64)nr->a1;
          stk[((sp + 1ULL) << 1ULL) + 1ULL] = mden;
          sp = sp + 2ULL;
        } else if (ar == CPC_AR_POOLED &&
                   (op == CPC_OP_REAL_ADD || op == CPC_OP_INT_ADD)) {
          if (sp + (u64)nr->a1 > stk_cap) { return 0ULL; }
          u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
          u32 k = 0u;
          while (k < nr->a1) {
            stk[sp << 1ULL] = (u64)cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
            stk[(sp << 1ULL) + 1ULL] = mden;
            sp = sp + 1ULL;
            k = k + 1u;
          }
        } else if (ar == CPC_AR_INLINE2 &&
                   (op == CPC_OP_REAL_MUL || op == CPC_OP_INT_MUL)) {
          if (sp >= stk_cap) { return 0ULL; }
          u64 cden = cpc_lin_const_den(in0_ptr, cert_ptr, nr->a0);
          u32 x_tid = nr->a1;
          if (cden == 0ULL) {
            cden = cpc_lin_const_den(in0_ptr, cert_ptr, nr->a1);
            if (cden == 0ULL) { return 0ULL; }
            x_tid = nr->a0;
          }
          if (mden * cden >= 0x04000000ULL) { return 0ULL; }
          stk[sp << 1ULL] = (u64)x_tid;
          stk[(sp << 1ULL) + 1ULL] = mden * cden;
          sp = sp + 1ULL;
        } else {
          return 0ULL;
        }
      }
    }
  }
  return (sp == 0ULL) ? lcm_val : 0ULL;
}

u64 cpc_lin_accum_expr(u64 work_ptr, u32 root_tid, i64 scale,
                       u64 vmap_ptr, u64 nv_and_sort, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = (nv_and_sort >> 32ULL) & 1ULL;
  u64 fast_mode = (nv_and_sort >> 33ULL) & 1ULL;
  u64 work_end = work_ptr + st->work_len;
  u64 acc_base = scratch_ptr;
  u64 ht_mask = 0ULL;
  if (fast_mode != 0ULL) {
    const u64 *fhdr = (const u64 *)scratch_ptr;
    ht_mask = fhdr[2];
    acc_base = scratch_ptr + fhdr[3];
  }
  u64 stk_base = acc_base + (n_vars << 3ULL);
  if (stk_base > work_end) {
    return 0ULL;
  }
  u64 stk_cap = (work_end - stk_base) >> 4ULL;
  if (stk_cap < 4ULL) {
    return 0ULL;
  }
  i64 *acc = (i64 *)acc_base;
  u64 *stk = (u64 *)stk_base;
  stk[0] = (u64)root_tid;
  stk[1] = (u64)scale;
  u64 sp = 1ULL;
  u64 budget = ((u64)st->total_nodes << 3ULL) + 64ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u32 tid = (u32)stk[sp << 1ULL];
    i64 sc = (i64)stk[(sp << 1ULL) + 1ULL];
    if ((u64)(sc + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
      return 0ULL;
    }
    u32 matched_var = 0u;
    if (fast_mode != 0ULL) {
      const u32 *ht = (const u32 *)(scratch_ptr + 1056ULL);
      u64 slot = (((u64)tid * 2654435761ULL) >> 16ULL) & ht_mask;
      u64 probes = 0ULL;
      while (probes <= ht_mask) {
        u64 hv = (u64)ht[slot];
        if (hv == 0ULL) {
          probes = ht_mask + 1ULL;
        } else if (hv < n_vars && cpc_aux_rd32(vmap_ptr, (1ULL + hv) << 2ULL) == (u64)tid) {
          i64 nv = acc[hv] + sc;
          if ((u64)(nv + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
            return 0ULL;
          }
          acc[hv] = nv;
          u64 *fhdr = (u64 *)scratch_ptr;
          u64 nd = fhdr[0];
          if (nd < 256ULL) {
            u32 *dirty = (u32 *)(scratch_ptr + 32ULL);
            dirty[nd] = (u32)hv;
            fhdr[0] = nd + 1ULL;
          } else {
            fhdr[1] = 1ULL;
          }
          matched_var = 1u;
          probes = ht_mask + 1ULL;
        } else {
          slot = (slot + 1ULL) & ht_mask;
          probes = probes + 1ULL;
        }
      }
    } else {
      u64 v = 1ULL;
      while (v < n_vars) {
        if (cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL) == (u64)tid) {
          i64 nv = acc[v] + sc;
          if ((u64)(nv + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
            return 0ULL;
          }
          acc[v] = nv;
          matched_var = 1u;
          v = n_vars;
        } else {
          v = v + 1ULL;
        }
      }
    }
    if (matched_var == 0u) {
      u64 penc = cpc_lin_scale_const(in0_ptr, cert_ptr, tid, sc, arith_sort);
      if ((penc & 1ULL) == 1ULL) {
        i64 prod = (i64)(penc >> 1ULL) - 0x10000000000000LL;
        i64 nv = acc[0] + prod;
        if ((u64)(nv + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
          return 0ULL;
        }
        acc[0] = nv;
      } else {
        const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
        u32 op = nr->op_ar & 0xFFFFu;
        u32 ar = nr->op_ar >> 16u;
        if (arith_sort != 0ULL && ar == CPC_AR_INLINE1 && op == CPC_OP_TO_REAL) {
          if (sp >= stk_cap) { return 0ULL; }
          stk[sp << 1ULL] = (u64)nr->a0;
          stk[(sp << 1ULL) + 1ULL] = (u64)sc;
          sp = sp + 1ULL;
        } else {
          u32 norm_op = op;
          if (arith_sort != 0ULL) {
            if (cpc_node_spack(in0_ptr, cert_ptr, tid) != CPC_SPACK_INT) {
              if (op == CPC_OP_REAL_ADD) { norm_op = CPC_OP_INT_ADD; }
              else if (op == CPC_OP_REAL_SUB) { norm_op = CPC_OP_INT_SUB; }
              else if (op == CPC_OP_REAL_MUL) { norm_op = CPC_OP_INT_MUL; }
              else if (op == CPC_OP_REAL_NEG_OP) { norm_op = CPC_OP_INT_NEG_OP; }
              else { return 0ULL; }
            }
          }
          if (ar == CPC_AR_INLINE1 && norm_op == CPC_OP_INT_NEG_OP) {
            if (sp >= stk_cap) { return 0ULL; }
            stk[sp << 1ULL] = (u64)nr->a0;
            stk[(sp << 1ULL) + 1ULL] = (u64)(-sc);
            sp = sp + 1ULL;
          } else if (ar == CPC_AR_INLINE2 && norm_op == CPC_OP_INT_ADD) {
            if (sp + 2ULL > stk_cap) { return 0ULL; }
            stk[sp << 1ULL] = (u64)nr->a0;
            stk[(sp << 1ULL) + 1ULL] = (u64)sc;
            stk[(sp + 1ULL) << 1ULL] = (u64)nr->a1;
            stk[((sp + 1ULL) << 1ULL) + 1ULL] = (u64)sc;
            sp = sp + 2ULL;
          } else if (ar == CPC_AR_POOLED && norm_op == CPC_OP_INT_ADD) {
            if (sp + (u64)nr->a1 > stk_cap) { return 0ULL; }
            u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
            u32 k = 0u;
            while (k < nr->a1) {
              stk[sp << 1ULL] = (u64)cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
              stk[(sp << 1ULL) + 1ULL] = (u64)sc;
              sp = sp + 1ULL;
              k = k + 1u;
            }
          } else if (ar == CPC_AR_INLINE2 && norm_op == CPC_OP_INT_SUB) {
            if (sp + 2ULL > stk_cap) { return 0ULL; }
            stk[sp << 1ULL] = (u64)nr->a0;
            stk[(sp << 1ULL) + 1ULL] = (u64)sc;
            stk[(sp + 1ULL) << 1ULL] = (u64)nr->a1;
            stk[((sp + 1ULL) << 1ULL) + 1ULL] = (u64)(-sc);
            sp = sp + 2ULL;
          } else if (ar == CPC_AR_INLINE2 && norm_op == CPC_OP_INT_MUL) {
            if (sp >= stk_cap) { return 0ULL; }
            u64 nenc = cpc_lin_scale_const(in0_ptr, cert_ptr, nr->a0, sc, arith_sort);
            u32 child = 0u;
            if ((nenc & 1ULL) == 1ULL) {
              child = nr->a1;
            } else {
              nenc = cpc_lin_scale_const(in0_ptr, cert_ptr, nr->a1, sc, arith_sort);
              if ((nenc & 1ULL) == 0ULL) { return 0ULL; }
              child = nr->a0;
            }
            i64 nsc = (i64)(nenc >> 1ULL) - 0x10000000000000LL;
            stk[sp << 1ULL] = (u64)child;
            stk[(sp << 1ULL) + 1ULL] = (u64)nsc;
            sp = sp + 1ULL;
          } else {
            return 0ULL;
          }
        }
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}

u64 cpc_match_lfk_atom(u64 work_ptr, u32 atom_tid, u64 neg_and_sort,
                       u64 vmap_ptr, u64 hyp_ptr, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 neg = neg_and_sort & 1ULL;
  u64 arith_sort = (neg_and_sort >> 1ULL) & 1ULL;
  u64 fast_mode = (neg_and_sort >> 2ULL) & 1ULL;
  u64 n_vars = neg_and_sort >> 32ULL;
  u32 cur_tid = atom_tid;
  u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, cur_tid);
  if (inner != CPC_NONE_ID) {
    cur_tid = inner;
    neg = 1ULL - neg;
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur_tid);
  if ((nr->op_ar >> 16u) != CPC_AR_INLINE2) {
    return 0ULL;
  }
  u32 op = nr->op_ar & 0xFFFFu;
  if (op == CPC_OP_DT_TESTER) {
    return 0ULL;
  }
  u32 lhs = nr->a0;
  u32 rhs = nr->a1;
  u64 lsp = cpc_node_spack(in0_ptr, cert_ptr, lhs);
  if (arith_sort == 0ULL) {
    if (lsp != CPC_SPACK_INT) { return 0ULL; }
  } else {
    if (lsp != CPC_SPACK_INT && lsp != CPC_SPACK_REAL) { return 0ULL; }
  }
  u32 is_int_atom = (lsp == CPC_SPACK_INT) ? 1u : 0u;
  u64 hhdr = cpc_aux_rd64(hyp_ptr, 0ULL);
  u64 hkind = hhdr & 0xFFULL;
  u64 nt = hhdr >> 8ULL;
  u32 op_le = (is_int_atom == 1u) ? CPC_OP_INT_LE : CPC_OP_REAL_LE;
  u32 op_lt = (is_int_atom == 1u) ? CPC_OP_INT_LT : CPC_OP_REAL_LT;
  u32 op_ge = (is_int_atom == 1u) ? CPC_OP_INT_GE : CPC_OP_REAL_GE;
  u32 op_gt = (is_int_atom == 1u) ? CPC_OP_INT_GT : CPC_OP_REAL_GT;
  u32 rel = 3u;
  u32 a = lhs;
  u32 b = rhs;
  if (op == op_le) {
    if (neg == 0ULL) { rel = 0u; } else { rel = 1u; a = rhs; b = lhs; }
  } else if (op == op_lt) {
    if (neg == 0ULL) { rel = 1u; } else { rel = 0u; a = rhs; b = lhs; }
  } else if (op == op_ge) {
    if (neg == 0ULL) { rel = 0u; a = rhs; b = lhs; } else { rel = 1u; }
  } else if (op == op_gt) {
    if (neg == 0ULL) { rel = 1u; a = rhs; b = lhs; } else { rel = 0u; }
  } else if (op == CPC_OP_EQ && neg == 0ULL) {
    rel = 2u;
  } else {
    return 0ULL;
  }
  u32 tight_add = 0u;
  if (hkind == 0ULL) {
    if (rel == 1u) {
      if (is_int_atom == 1u) { tight_add = 1u; }
    } else if (rel != 0u && rel != 2u) {
      return 0ULL;
    }
  } else if (hkind == 1ULL) {
    if (rel != 1u) { return 0ULL; }
  } else if (hkind == 2ULL) {
    if (rel != 2u) { return 0ULL; }
  } else {
    return 0ULL;
  }
  u64 acc_base = scratch_ptr;
  if (fast_mode != 0ULL) {
    const u64 *fhdr = (const u64 *)scratch_ptr;
    acc_base = scratch_ptr + fhdr[3];
  }
  i64 scale = 1LL;
  if (is_int_atom == 0u && arith_sort != 0ULL) {
    u64 lcm_scr = (fast_mode != 0ULL) ? (acc_base + (n_vars << 3ULL)) : scratch_ptr;
    u64 sa = cpc_lin_expr_lcm(work_ptr, a, vmap_ptr, n_vars, lcm_scr);
    if (sa == 0ULL) { return 0ULL; }
    u64 sb = cpc_lin_expr_lcm(work_ptr, b, vmap_ptr, n_vars, lcm_scr);
    if (sb == 0ULL) { return 0ULL; }
    u64 g_ab = cpc_gcd64(sa, sb);
    u64 q_b = sb / g_ab;
    if (q_b >= 0x04000000ULL || sa * q_b >= 0x04000000ULL) { return 0ULL; }
    scale = (i64)(sa * q_b);
  }
  i64 *acc = (i64 *)acc_base;
  if (fast_mode == 0ULL) {
    u64 v = 0ULL;
    while (v < n_vars) {
      acc[v] = 0LL;
      v = v + 1ULL;
    }
  }
  if (tight_add == 1u) {
    acc[0] = 1LL;
  }
  u64 nv_sort = n_vars | (arith_sort << 32ULL) | (fast_mode << 33ULL);
  u64 ok = 1ULL;
  if (cpc_lin_accum_expr(work_ptr, a, scale, vmap_ptr, nv_sort, scratch_ptr) == 0ULL) {
    ok = 0ULL;
  }
  if (ok == 1ULL) {
    if (cpc_lin_accum_expr(work_ptr, b, -scale, vmap_ptr, nv_sort, scratch_ptr) == 0ULL) {
      ok = 0ULL;
    }
  }
  if (ok == 1ULL && scale > 1LL) {
    u64 g = (u64)scale;
    u64 v = 0ULL;
    while (v < n_vars) {
      i64 av = acc[v];
      u64 mag = (av < 0LL) ? (u64)(-av) : (u64)av;
      g = cpc_gcd64(g, mag);
      v = v + 1ULL;
    }
    if (g > 1ULL) {
      v = 0ULL;
      while (v < n_vars) {
        i64 av = acc[v];
        if (av < 0LL) {
          acc[v] = -(i64)(((u64)(-av)) / g);
        } else {
          acc[v] = (i64)(((u64)av) / g);
        }
        v = v + 1ULL;
      }
    }
  }
  if (ok == 1ULL) {
    u64 j = 0ULL;
    while (j < nt && ok == 1ULL) {
      u64 tv = cpc_aux_rd64(hyp_ptr, (1ULL + (j << 1ULL)) << 3ULL);
      i64 tc = (i64)cpc_aux_rd64(hyp_ptr, (2ULL + (j << 1ULL)) << 3ULL);
      if (tv >= n_vars || (u64)(tc + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
        ok = 0ULL;
      } else {
        i64 nv = acc[tv] - tc;
        if ((u64)(nv + 0xFFFFFFFFFFFFFLL) > 0x1FFFFFFFFFFFFEULL) {
          ok = 0ULL;
        } else {
          acc[tv] = nv;
          if (fast_mode != 0ULL && tv != 0ULL) {
            u64 *fhdr = (u64 *)scratch_ptr;
            u64 nd = fhdr[0];
            if (nd < 256ULL) {
              u32 *dirty = (u32 *)(scratch_ptr + 32ULL);
              dirty[nd] = (u32)tv;
              fhdr[0] = nd + 1ULL;
            } else {
              fhdr[1] = 1ULL;
            }
          }
        }
      }
      j = j + 1ULL;
    }
  }
  if (fast_mode != 0ULL) {
    u64 *fhdr = (u64 *)scratch_ptr;
    u64 nd = fhdr[0];
    u64 ovf = fhdr[1];
    if (acc[0] != 0LL) {
      ok = 0ULL;
      acc[0] = 0LL;
    }
    if (ovf == 0ULL) {
      const u32 *dirty = (const u32 *)(scratch_ptr + 32ULL);
      u64 di = 0ULL;
      while (di < nd) {
        u64 dv = (u64)dirty[di];
        if (dv < n_vars && acc[dv] != 0LL) {
          ok = 0ULL;
          acc[dv] = 0LL;
        }
        di = di + 1ULL;
      }
    } else {
      u64 v = 1ULL;
      while (v < n_vars) {
        if (acc[v] != 0LL) {
          ok = 0ULL;
          acc[v] = 0LL;
        }
        v = v + 1ULL;
      }
    }
    fhdr[0] = 0ULL;
    fhdr[1] = 0ULL;
    return ok;
  }
  if (ok == 0ULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    if (acc[v] != 0LL) { return 0ULL; }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 cpc_justify_lfk_hyp(u64 work_ptr, u64 step_ptr, u64 vmap_ptr,
                        u64 nv_and_sort, u64 hyp_ptr, u64 scratch_ptr) {
  u64 hhdr0 = cpc_aux_rd64(hyp_ptr, 0ULL);
  if ((hhdr0 & 0xFFULL) == 1ULL && (hhdr0 >> 8ULL) == 1ULL) {
    u64 tv0 = cpc_aux_rd64(hyp_ptr, 8ULL);
    i64 tc0 = (i64)cpc_aux_rd64(hyp_ptr, 16ULL);
    if (tv0 == 0ULL && tc0 < 0LL) {
      return 1ULL;
    }
  }
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = (nv_and_sort >> 32ULL) & 1ULL;
  u64 fast_mode = (nv_and_sort >> 33ULL) & 1ULL;
  u64 hint_k = nv_and_sort >> 34ULL;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u64 tag_pos = (arith_sort << 1ULL) | (fast_mode << 2ULL) | (n_vars << 32ULL);
  u64 tag_neg = 1ULL | (arith_sort << 1ULL) | (fast_mode << 2ULL) | (n_vars << 32ULL);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      if (cpc_match_lfk_atom(work_ptr, ftid, tag_pos, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_match_lfk_atom(work_ptr, cur, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_match_lfk_atom(work_ptr, nr->a0, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      if (hint_k < (u64)nr->a1) {
        u32 hlk = cpc_rd_u32(pbase, (u64)nr->a0 + hint_k);
        if (cpc_match_lfk_atom(work_ptr, hlk, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
          return 1ULL;
        }
      }
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_match_lfk_atom(work_ptr, lk, tag_neg, vmap_ptr, hyp_ptr, scratch_ptr) == 1ULL) {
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

u64 cpc_validate_vmap(u64 work_ptr, u64 vmap_ptr, u64 n_vars, u64 start_idx, u64 arith_sort) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 v = start_idx;
  while (v < n_vars) {
    u64 tid = cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL);
    if (tid >= (u64)st->total_nodes) {
      return 0ULL;
    }
    u64 spk = cpc_node_spack(in0_ptr, cert_ptr, (u32)tid);
    if (arith_sort == 0ULL) {
      if (spk != CPC_SPACK_INT) { return 0ULL; }
    } else {
      if (spk != CPC_SPACK_INT && spk != CPC_SPACK_REAL) { return 0ULL; }
    }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 cpc_check_ord_edges(u64 work_ptr, u64 step_ptr, u64 ord_ptr,
                        u64 vmap_ptr, u64 nv_and_sort, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 n_vars = nv_and_sort & 0xFFFFFFFFULL;
  u64 arith_sort = nv_and_sort >> 32ULL;
  u64 n_edges = cpc_aux_rd64(ord_ptr, 8ULL);
  u64 *tmp_hyp = (u64 *)scratch_ptr;
  u64 sub_scr = scratch_ptr + 64ULL;
  u64 nv1 = n_vars + 1ULL;
  u64 avail = (work_ptr + st->work_len) - sub_scr;
  u64 ht_cap = 16ULL;
  while (ht_cap < (nv1 << 1ULL) && ht_cap < 0x1000000ULL) {
    ht_cap = ht_cap << 1ULL;
  }
  u64 acc_off = 1056ULL + (ht_cap << 2ULL);
  u64 fast_mode = 0ULL;
  if (ht_cap >= (nv1 << 1ULL) && acc_off + (nv1 << 3ULL) + 64ULL <= avail) {
    fast_mode = 1ULL;
    u64 *fhdr = (u64 *)sub_scr;
    fhdr[0] = 0ULL;
    fhdr[1] = 0ULL;
    fhdr[2] = ht_cap - 1ULL;
    fhdr[3] = acc_off;
    u32 *ht = (u32 *)(sub_scr + 1056ULL);
    u64 hi0 = 0ULL;
    while (hi0 < ht_cap) {
      ht[hi0] = 0u;
      hi0 = hi0 + 1ULL;
    }
    u64 ht_mask = ht_cap - 1ULL;
    u64 vi = 1ULL;
    while (vi < nv1) {
      u64 vtid = cpc_aux_rd32(vmap_ptr, (1ULL + vi) << 2ULL);
      u64 slot = ((vtid * 2654435761ULL) >> 16ULL) & ht_mask;
      u64 pr = 0ULL;
      while (pr < ht_cap && ht[slot] != 0u) {
        slot = (slot + 1ULL) & ht_mask;
        pr = pr + 1ULL;
      }
      if (pr < ht_cap) {
        ht[slot] = (u32)vi;
      }
      vi = vi + 1ULL;
    }
    i64 *acc = (i64 *)(sub_scr + acc_off);
    u64 ai = 0ULL;
    while (ai < nv1) {
      acc[ai] = 0LL;
      ai = ai + 1ULL;
    }
  }
  u64 e = 0ULL;
  while (e < n_edges) {
    u64 uv = cpc_aux_rd64(ord_ptr, (2ULL + (e << 1ULL)) << 3ULL);
    u64 eu = uv & 0xFFFFFFFFULL;
    u64 ev = uv >> 32ULL;
    i64 ek = (i64)cpc_aux_rd64(ord_ptr, (3ULL + (e << 1ULL)) << 3ULL);
    if (eu >= n_vars || ev >= n_vars) { return 0ULL; }
    if (ek <= -0x10000000000000LL || ek >= 0x10000000000000LL) { return 0ULL; }
    tmp_hyp[0] = (3ULL << 8ULL);
    tmp_hyp[1] = eu + 1ULL;
    tmp_hyp[2] = 1ULL;
    tmp_hyp[3] = ev + 1ULL;
    tmp_hyp[4] = (u64)(-1LL);
    tmp_hyp[5] = 0ULL;
    tmp_hyp[6] = (u64)(-ek);
    u64 nvs = nv1 | (arith_sort << 32ULL) | (fast_mode << 33ULL) | (e << 34ULL);
    if (cpc_justify_lfk_hyp(work_ptr, step_ptr, vmap_ptr, nvs, (u64)tmp_hyp, sub_scr) == 0ULL) {
      return 0ULL;
    }
    e = e + 1ULL;
  }
  return 1ULL;
}

u64 cpc_check_sub_lfk(u64 work_ptr, u64 step_ptr, u64 mode_flags) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_LFK || flags > 1u || na != 4u) {
    return 0ULL;
  }
  if (flags == 1u && (mode_flags & CPC_MODE_ALLOW_SUB_EXT) == 0ULL) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 lp_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 lp_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 lc_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 lc_len = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((lp_off & 7ULL) != 0ULL || lp_off > aux_bytes || lp_len > aux_bytes - lp_off) {
    return 0ULL;
  }
  if ((lp_len & 7ULL) != 0ULL || lp_len < 16ULL) {
    return 0ULL;
  }
  u64 lp_ptr = aux_base + lp_off;
  u64 scr_base = work_ptr + st->scratch_off;
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) {
    sub_wlen = 0x40000000ULL;
  }
  if (flags == 0u) {
    if ((lc_off & 7ULL) != 0ULL || lc_off > aux_bytes || lc_len > aux_bytes - lc_off) {
      return 0ULL;
    }
    if ((lc_len & 7ULL) != 0ULL || lc_len < 16ULL) {
      return 0ULL;
    }
    if (!(lp_off + lp_len <= lc_off || lc_off + lc_len <= lp_off)) {
      return 0ULL;
    }
    u64 h0 = cpc_aux_rd64(lp_ptr, 0ULL);
    u64 h1 = cpc_aux_rd64(lp_ptr, 8ULL);
    if ((h0 & 0xFFFFFFFFULL) != (u64)CPC_LFK1_MAGIC) {
      return 0ULL;
    }
    u64 n_vars = h0 >> 32ULL;
    u64 n_hyps = h1 & 0xFFFFFFFFULL;
    if (n_vars == 0ULL || n_vars > CPC_MAX_SUB_COUNT || n_hyps == 0ULL) {
      return 0ULL;
    }
    u64 end_ab = (lp_off + lp_len > lc_off + lc_len) ? (lp_off + lp_len) : (lc_off + lc_len);
    u64 vmap_off = (end_ab + 7ULL) & ~7ULL;
    if (vmap_off > aux_bytes || ((n_vars + 1ULL) << 2ULL) > aux_bytes - vmap_off) {
      return 0ULL;
    }
    u64 vmap_ptr = aux_base + vmap_off;
    u64 arith_sort = cpc_aux_rd32(vmap_ptr, 0ULL);
    if (arith_sort > 1ULL) {
      return 0ULL;
    }
    if (arith_sort == 1ULL && (mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_validate_vmap(work_ptr, vmap_ptr, n_vars, 1ULL, arith_sort) == 0ULL) {
      return 0ULL;
    }
    if (sub_wlen < (n_vars << 3ULL) + 64ULL) {
      return 0ULL;
    }
    u64 ht_cap = 16ULL;
    while (ht_cap < (n_vars << 1ULL) && ht_cap < 0x1000000ULL) {
      ht_cap = ht_cap << 1ULL;
    }
    u64 acc_off = 1056ULL + (ht_cap << 2ULL);
    u64 fast_mode = 0ULL;
    if (ht_cap >= (n_vars << 1ULL) && acc_off + (n_vars << 3ULL) + 64ULL <= sub_wlen) {
      fast_mode = 1ULL;
      u64 *fhdr = (u64 *)scr_base;
      fhdr[0] = 0ULL;
      fhdr[1] = 0ULL;
      fhdr[2] = ht_cap - 1ULL;
      fhdr[3] = acc_off;
      u32 *ht = (u32 *)(scr_base + 1056ULL);
      u64 hi0 = 0ULL;
      while (hi0 < ht_cap) {
        ht[hi0] = 0u;
        hi0 = hi0 + 1ULL;
      }
      u64 ht_mask = ht_cap - 1ULL;
      u64 vi = 1ULL;
      while (vi < n_vars) {
        u64 vtid = cpc_aux_rd32(vmap_ptr, (1ULL + vi) << 2ULL);
        u64 slot = ((vtid * 2654435761ULL) >> 16ULL) & ht_mask;
        u64 pr = 0ULL;
        while (pr < ht_cap && ht[slot] != 0u) {
          slot = (slot + 1ULL) & ht_mask;
          pr = pr + 1ULL;
        }
        if (pr < ht_cap) {
          ht[slot] = (u32)vi;
        }
        vi = vi + 1ULL;
      }
      i64 *acc = (i64 *)(scr_base + acc_off);
      u64 ai = 0ULL;
      while (ai < n_vars) {
        acc[ai] = 0LL;
        ai = ai + 1ULL;
      }
    }
    u64 pos_w = 2ULL;
    u64 plen_w = lp_len >> 3ULL;
    u64 hi = 0ULL;
    while (hi < n_hyps) {
      if (pos_w >= plen_w) { return 0ULL; }
      u64 hhdr = cpc_aux_rd64(lp_ptr, pos_w << 3ULL);
      u64 nt = hhdr >> 8ULL;
      if ((hhdr & 0xFFULL) > 2ULL || nt >= 0x1000000ULL || nt > plen_w ||
          pos_w + 1ULL + (nt << 1ULL) > plen_w) {
        return 0ULL;
      }
      u64 nvs = n_vars | (arith_sort << 32ULL) | (fast_mode << 33ULL) | (hi << 34ULL);
      if (cpc_justify_lfk_hyp(work_ptr, step_ptr, vmap_ptr, nvs,
                              lp_ptr + (pos_w << 3ULL), scr_base) == 0ULL) {
        return 0ULL;
      }
      pos_w = pos_w + 1ULL + (nt << 1ULL);
      hi = hi + 1ULL;
    }
    if (pos_w != plen_w) {
      return 0ULL;
    }
    u64 lfk_r = lfk_check_bytes(lp_ptr, lp_len, aux_base + lc_off, lc_len, scr_base, sub_wlen);
    return (lfk_r == 1ULL) ? 1ULL : 0ULL;
  }
  if (lc_len != 0ULL) {
    return 0ULL;
  }
  u64 oh0 = cpc_aux_rd64(lp_ptr, 0ULL);
  u64 n_edges = cpc_aux_rd64(lp_ptr, 8ULL);
  if ((oh0 & 0xFFFFFFFFULL) != (u64)CPC_ORD1_MAGIC) {
    return 0ULL;
  }
  u64 n_vars = oh0 >> 32ULL;
  if (n_vars == 0ULL || n_vars > CPC_MAX_SUB_COUNT || n_edges > CPC_MAX_SUB_COUNT) {
    return 0ULL;
  }
  if (lp_len != ((2ULL + (n_edges << 1ULL)) << 3ULL)) {
    return 0ULL;
  }
  u64 vmap_off = (lp_off + lp_len + 7ULL) & ~7ULL;
  if (vmap_off > aux_bytes || ((n_vars + 2ULL) << 2ULL) > aux_bytes - vmap_off) {
    return 0ULL;
  }
  u64 vmap_ptr = aux_base + vmap_off;
  u64 arith_sort = cpc_aux_rd32(vmap_ptr, 0ULL);
  if (arith_sort > 1ULL) {
    return 0ULL;
  }
  if (arith_sort == 1ULL && (mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL) {
    return 0ULL;
  }
  if (cpc_validate_vmap(work_ptr, vmap_ptr, n_vars + 1ULL, 1ULL, arith_sort) == 0ULL) {
    return 0ULL;
  }
  if (sub_wlen < ((n_vars + 1ULL) << 3ULL) + 128ULL) {
    return 0ULL;
  }
  if (cpc_check_ord_edges(work_ptr, step_ptr, lp_ptr, vmap_ptr,
                          n_vars | (arith_sort << 32ULL), scr_base) == 0ULL) {
    return 0ULL;
  }
  u64 ord_r = order_check_unsat_bytes(lp_ptr, lp_len, 0ULL, 0ULL, scr_base, sub_wlen);
  return (ord_r == 1ULL) ? 1ULL : 0ULL;
}

u64 cpc_match_bb_path_bound(u64 path_ptr, u64 depth, u64 vmap_ptr, u64 n_vars, u64 hyp_ptr) {
  u64 hhdr = cpc_aux_rd64(hyp_ptr, 0ULL);
  if ((hhdr & 0xFFULL) != 0ULL || (hhdr >> 8ULL) != 2ULL) {
    return 0ULL;
  }
  u64 v0 = cpc_aux_rd64(hyp_ptr, 8ULL);
  i64 c0 = (i64)cpc_aux_rd64(hyp_ptr, 16ULL);
  u64 v1 = cpc_aux_rd64(hyp_ptr, 24ULL);
  i64 c1 = (i64)cpc_aux_rd64(hyp_ptr, 32ULL);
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
  u64 var_tid = cpc_aux_rd32(vmap_ptr, (1ULL + var_idx) << 2ULL);
  const u64 *p = (const u64 *)path_ptr;
  u64 d = 0ULL;
  while (d < depth) {
    u64 pv = p[d * 3ULL];
    i64 pk = (i64)p[d * 3ULL + 1ULL];
    u64 pdir = p[d * 3ULL + 2ULL];
    if (pk <= -0x20000000000000LL || pk >= 0x20000000000000LL) {
      return 0ULL;
    }
    if (pv == var_tid) {
      if (pdir == 0ULL && var_c == 1LL && cst_c == -pk) { return 1ULL; }
      if (pdir == 1ULL && var_c == -1LL && cst_c == pk) { return 1ULL; }
    }
    d = d + 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_bb_leaf(u64 work_ptr, u64 step_ptr, u64 node_ptr,
                      u64 path_ptr, u64 depth, u64 leaf_work) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  u64 lp_off = cpc_aux_rd32(node_ptr, 4ULL);
  u64 lp_len = cpc_aux_rd32(node_ptr, 8ULL);
  u64 lc_off = cpc_aux_rd32(node_ptr, 12ULL);
  u64 lc_len = cpc_aux_rd32(node_ptr, 16ULL);
  if ((lp_off & 7ULL) != 0ULL || (lc_off & 7ULL) != 0ULL) {
    return 0ULL;
  }
  if (lp_off > aux_bytes || lp_len > aux_bytes - lp_off) { return 0ULL; }
  if (lc_off > aux_bytes || lc_len > aux_bytes - lc_off) { return 0ULL; }
  if ((lp_len & 7ULL) != 0ULL || lp_len < 16ULL) { return 0ULL; }
  if ((lc_len & 7ULL) != 0ULL || lc_len < 16ULL) { return 0ULL; }
  if (!(lp_off + lp_len <= lc_off || lc_off + lc_len <= lp_off)) { return 0ULL; }
  u64 lp_ptr = aux_base + lp_off;
  u64 h0 = cpc_aux_rd64(lp_ptr, 0ULL);
  u64 h1 = cpc_aux_rd64(lp_ptr, 8ULL);
  if ((h0 & 0xFFFFFFFFULL) != (u64)CPC_LFK1_MAGIC) { return 0ULL; }
  u64 n_vars = h0 >> 32ULL;
  u64 n_hyps = h1 & 0xFFFFFFFFULL;
  if (n_vars == 0ULL || n_vars > CPC_MAX_SUB_COUNT || n_hyps == 0ULL) { return 0ULL; }
  u64 end_ab = (lp_off + lp_len > lc_off + lc_len) ? (lp_off + lp_len) : (lc_off + lc_len);
  u64 vmap_off = (end_ab + 7ULL) & ~7ULL;
  if (vmap_off > aux_bytes || ((n_vars + 1ULL) << 2ULL) > aux_bytes - vmap_off) {
    return 0ULL;
  }
  u64 vmap_ptr = aux_base + vmap_off;
  if (cpc_aux_rd32(vmap_ptr, 0ULL) != 0ULL) {
    return 0ULL;
  }
  if (cpc_validate_vmap(work_ptr, vmap_ptr, n_vars, 1ULL, 0ULL) == 0ULL) {
    return 0ULL;
  }
  u64 work_end = work_ptr + st->work_len;
  if (leaf_work > work_end) { return 0ULL; }
  u64 leaf_wlen = ((work_end - leaf_work) >> 3ULL) << 3ULL;
  if (leaf_wlen > 0x40000000ULL) {
    leaf_wlen = 0x40000000ULL;
  }
  if (leaf_wlen < (n_vars << 3ULL) + 64ULL) {
    return 0ULL;
  }
  u64 pos_w = 2ULL;
  u64 plen_w = lp_len >> 3ULL;
  u64 hi = 0ULL;
  while (hi < n_hyps) {
    if (pos_w >= plen_w) { return 0ULL; }
    u64 hhdr = cpc_aux_rd64(lp_ptr, pos_w << 3ULL);
    u64 nt = hhdr >> 8ULL;
    if ((hhdr & 0xFFULL) > 2ULL || nt >= 0x1000000ULL || nt > plen_w ||
        pos_w + 1ULL + (nt << 1ULL) > plen_w) {
      return 0ULL;
    }
    u64 hyp_ptr = lp_ptr + (pos_w << 3ULL);
    u64 hyp_ok = 0ULL;
    if ((hhdr & 0xFFULL) == 0ULL && nt == 2ULL) {
      hyp_ok = cpc_match_bb_path_bound(path_ptr, depth, vmap_ptr, n_vars, hyp_ptr);
    }
    if (hyp_ok == 0ULL) {
      if (cpc_justify_lfk_hyp(work_ptr, step_ptr, vmap_ptr, n_vars,
                              hyp_ptr, leaf_work) == 0ULL) {
        return 0ULL;
      }
    }
    pos_w = pos_w + 1ULL + (nt << 1ULL);
    hi = hi + 1ULL;
  }
  if (pos_w != plen_w) { return 0ULL; }
  u64 lr = lfk_check_bytes(lp_ptr, lp_len, aux_base + lc_off, lc_len, leaf_work, leaf_wlen);
  return (lr == 1ULL) ? 1ULL : 0ULL;
}

u64 cpc_check_sub_lia_bb(u64 work_ptr, u64 step_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_LIA || flags != 0u || na != 3u) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 tree_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 n_nodes = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 root_idx = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  if (n_nodes == 0ULL || n_nodes > CPC_MAX_SUB_COUNT || root_idx >= n_nodes) {
    return 0ULL;
  }
  if (tree_off > aux_bytes || n_nodes * 24ULL > aux_bytes - tree_off) {
    return 0ULL;
  }
  u64 tree_ptr = aux_base + tree_off;
  u64 i = 0ULL;
  while (i < n_nodes) {
    if (cpc_aux_rd32(tree_ptr, i * 24ULL) > 1ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen < 2048ULL) {
    return 0ULL;
  }
  u64 p_pool_off = CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  u64 p_lit_base = in0_ptr + ((p_pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL);
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_base = cert_ptr + ((c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL);
  u64 total_lits = (u64)ph->n_lit + (u64)ch->n_lit_x;
  u64 base_w = work_ptr + st->scratch_off;
  u64 *dfs_idx = (u64 *)base_w;
  u64 *dfs_st = (u64 *)(base_w + 256ULL);
  u64 path_ptr = base_w + 512ULL;
  u64 leaf_work = base_w + 1280ULL;
  dfs_idx[0] = root_idx;
  dfs_st[0] = 0ULL;
  u64 sp = 1ULL;
  u64 depth = 0ULL;
  u64 budget = (n_nodes << 2ULL) + 16ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    u64 idx = dfs_idx[sp - 1ULL];
    u64 phase = dfs_st[sp - 1ULL];
    u64 nptr = tree_ptr + idx * 24ULL;
    u64 tag = cpc_aux_rd32(nptr, 0ULL);
    if (tag == 0ULL) {
      if (cpc_check_bb_leaf(work_ptr, step_ptr, nptr, path_ptr, depth, leaf_work) == 0ULL) {
        return 0ULL;
      }
      sp = sp - 1ULL;
    } else {
      u64 var_tid = cpc_aux_rd32(nptr, 4ULL);
      u64 flit = cpc_aux_rd32(nptr, 8ULL);
      u64 sgn = cpc_aux_rd32(nptr, 12ULL);
      u64 lidx = cpc_aux_rd32(nptr, 16ULL);
      u64 ridx = cpc_aux_rd32(nptr, 20ULL);
      if (lidx >= idx || ridx >= idx || var_tid >= (u64)st->total_nodes) {
        return 0ULL;
      }
      if (cpc_node_spack(in0_ptr, cert_ptr, (u32)var_tid) != CPC_SPACK_INT) {
        return 0ULL;
      }
      if (flit >= total_lits || sgn > 1ULL) {
        return 0ULL;
      }
      u64 mag = (flit < (u64)ph->n_lit)
        ? cpc_rd_u64(p_lit_base, flit)
        : cpc_rd_u64(c_lit_base, flit - (u64)ph->n_lit);
      if (mag >= 0x10000000000000ULL) {
        return 0ULL;
      }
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

theorem cpcSubCcLfkFns_wf : ∀ f ∈ cpc_sub_cc_lfk_fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
