/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared CPC/Sundance Built-in Proof Rules (`Cpc.CheckCore.Src.Rules`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function, `0` recursion, `0` per-step
typing rescans) implementation of the shared rule families over `CpcState` and combined
`PROB ‖ CERT.NODEX` addressing (`cpc_node_addr`, `cpc_local_pool_base`):

1. **21 Tseitin CNF axiom rules (`0x0040..0x0054`, `cpc_check_tseitin`):**
   - `O(1)` premise-indexed `cnfAndPos` projection (`fact_arr[prem0]`) plus 2-lit, 3-lit, and
     $n$-ary clausal tautology forms across both `.inline2` and `.pooled` Boolean nodes.
2. **8 Algebraic datatype rules (`0x00D0..0x00D8`, `cpc_check_dt_*`):**
   - `dtSplit`, `dtTesterSplit` (1-ctor, 2-ctor `.inline2`, and $n$-ctor `.pooled` forms using
     canonical `.inline2 [ctorSym, scrut]` `CPC_OP_DT_TESTER`), `dtInjective`, `dtClash`,
     `dtCollapseSelector`, `dtCollapseTester`, `dtCycle`, and `dtConsEq`.
3. **Quantifier & Skolem rules (`0x00C0..0x00C2`, `cpc_check_subst_iter`, `cpc_check_dt_quant`):**
   - Zero-recursion iterative worklist substitution in `work[scratch_off ..< work_len]` across
     `PROB ‖ CERT.NODEX` (handling `.inline2 [ctorSym, scrut]` `CPC_OP_DT_TESTER` and supporting
     both clausal `(¬ ∀) ∨ body[t/v]` and premise-driven `∀ ⊢ body[t/v]` `instantiate`, plus
     `(¬ body[t/v]) ∨ (∃)` `skolemize` / `skolemIntro`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt

public section

run_cmd elabProjectC0 (postlude := true) `cpc_rules "
#include \"cpc_rules_internal.h\"

extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_local_pool_base(u64 in0_ptr, u64 cert_ptr, u32 is_cert);
extern u32 cpc_op_child_at(u64 pool_base, u32 ar, u32 a0, u32 a1, u32 j);
extern u64 cpc_prob_dt_off(u64 in0_ptr);

u64 cpc_node_is_var_sym(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nid);
  if (nr->op_ar != (CPC_OP_SYM_REF | (CPC_AR_SYM_REF << 16u)) || nr->a1 != 0u) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u32 sym_id = nr->a0;
  u64 sym_addr = (sym_id < ph->n_syms)
    ? (in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)sym_id) << 4ULL))
    : (cert_ptr + CPC_CERT_HDR_BYTES +
        (((u64)((const CpcCertHdr *)cert_ptr)->n_sorts_x + (u64)(sym_id - ph->n_syms)) << 4ULL));
  const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
  return ((yr->kind_arity & 0xFFu) == CPC_SYM_VAR) ? 1ULL : 0ULL;
}

u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u32 is_cert = (nid < ph->n_nodes) ? 0u : 1u;
  return cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
}

u32 cpc_unwrap_not(u64 in0_ptr, u64 cert_ptr, u32 tid) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 want_op_ar = CPC_OP_NOT | (CPC_AR_INLINE1 << 16u);
  if (nr->op_ar == want_op_ar) {
    return nr->a0;
  }
  return CPC_NONE_ID;
}

u64 cpc_match_not(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 inner) {
  u32 a = cpc_unwrap_not(in0_ptr, cert_ptr, tid);
  return (a != CPC_NONE_ID && a == inner) ? 1ULL : 0ULL;
}

u64 cpc_child_in_op(u64 in0_ptr, u64 cert_ptr, u32 parent_tid, u32 want_op, u32 child_tid) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, parent_tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (op != want_op) {
    return 0ULL;
  }
  if (ar == CPC_AR_INLINE2) {
    if (nr->a0 == child_tid) {
      return 1ULL;
    }
    return (nr->a1 == child_tid) ? 1ULL : 0ULL;
  }
  if (ar == CPC_AR_POOLED) {
    u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, parent_tid);
    u32 k = 0u;
    while (k < nr->a1) {
      if (cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k) == child_tid) {
        return 1ULL;
      }
      k = k + 1u;
    }
  }
  return 0ULL;
}

u64 cpc_bin_children(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 want_op) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (op != want_op) {
    return CPC_BAD_NAT;
  }
  if (ar == CPC_AR_INLINE2) {
    return (u64)nr->a0 | ((u64)nr->a1 << 32ULL);
  }
  if (ar == CPC_AR_POOLED && nr->a1 == 2u) {
    u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
    u32 c0 = cpc_rd_u32(pbase, (u64)nr->a0);
    u32 c1 = cpc_rd_u32(pbase, (u64)nr->a0 + 1ULL);
    return (u64)c0 | ((u64)c1 << 32ULL);
  }
  return CPC_BAD_NAT;
}

u64 cpc_check_tseitin_2lit(u64 in0_ptr, u64 cert_ptr, u32 opc, u32 l0, u32 l1) {
  if (opc == CPC_STEP_CNF_AND_POS) {
    u32 a = cpc_unwrap_not(in0_ptr, cert_ptr, l0);
    if (a == CPC_NONE_ID) {
      return 0ULL;
    }
    return cpc_child_in_op(in0_ptr, cert_ptr, a, CPC_OP_AND, l1);
  }
  if (opc == CPC_STEP_CNF_OR_NEG) {
    u32 p = cpc_unwrap_not(in0_ptr, cert_ptr, l1);
    if (p == CPC_NONE_ID) {
      return 0ULL;
    }
    return cpc_child_in_op(in0_ptr, cert_ptr, l0, CPC_OP_OR, p);
  }
  if (opc == CPC_STEP_CNF_IMP_NEG1) {
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, l0);
    if (nr->op_ar != (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
      return 0ULL;
    }
    return (nr->a0 == l1) ? 1ULL : 0ULL;
  }
  if (opc == CPC_STEP_CNF_IMP_NEG2) {
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, l0);
    if (nr->op_ar != (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
      return 0ULL;
    }
    return cpc_match_not(in0_ptr, cert_ptr, l1, nr->a1);
  }
  return 0ULL;
}

u64 cpc_check_tseitin_3lit(u64 in0_ptr, u64 cert_ptr, u32 opc, u32 l0, u64 l1_l2_packed) {
  u32 l1 = (u32)l1_l2_packed;
  u32 l2 = (u32)(l1_l2_packed >> 32ULL);
  if (opc == CPC_STEP_CNF_AND_NEG) {
    u64 pq = cpc_bin_children(in0_ptr, cert_ptr, l0, CPC_OP_AND);
    if (pq == CPC_BAD_NAT) {
      return 0ULL;
    }
    if (cpc_match_not(in0_ptr, cert_ptr, l1, (u32)pq) == 0ULL) {
      return 0ULL;
    }
    return cpc_match_not(in0_ptr, cert_ptr, l2, (u32)(pq >> 32ULL));
  }
  if (opc == CPC_STEP_CNF_OR_POS) {
    u32 o = cpc_unwrap_not(in0_ptr, cert_ptr, l0);
    if (o == CPC_NONE_ID) {
      return 0ULL;
    }
    u64 pq = cpc_bin_children(in0_ptr, cert_ptr, o, CPC_OP_OR);
    if (pq == CPC_BAD_NAT) {
      return 0ULL;
    }
    return ((u32)pq == l1 && (u32)(pq >> 32ULL) == l2) ? 1ULL : 0ULL;
  }
  if (opc == CPC_STEP_CNF_IMP_POS) {
    u32 f = cpc_unwrap_not(in0_ptr, cert_ptr, l0);
    if (f == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, f);
    if (nr->op_ar != (CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u))) {
      return 0ULL;
    }
    if (l2 != nr->a1) {
      return 0ULL;
    }
    return cpc_match_not(in0_ptr, cert_ptr, l1, nr->a0);
  }
  if (opc >= CPC_STEP_CNF_EQV_POS1 && opc <= CPC_STEP_CNF_EQV_NEG2) {
    u32 f = (opc <= CPC_STEP_CNF_EQV_POS2) ? cpc_unwrap_not(in0_ptr, cert_ptr, l0) : l0;
    if (f == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, f);
    if (nr->op_ar != (CPC_OP_EQ | (CPC_AR_INLINE2 << 16u))) {
      return 0ULL;
    }
    u32 p = nr->a0;
    u32 q = nr->a1;
    if (cpc_node_spack(in0_ptr, cert_ptr, p) != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    if (opc == CPC_STEP_CNF_EQV_POS1) {
      if (l2 != q) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l1, p);
    }
    if (opc == CPC_STEP_CNF_EQV_POS2) {
      if (l1 != p) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l2, q);
    }
    if (opc == CPC_STEP_CNF_EQV_NEG1) {
      return (l1 == p && l2 == q) ? 1ULL : 0ULL;
    }
    if (cpc_match_not(in0_ptr, cert_ptr, l1, p) == 0ULL) {
      return 0ULL;
    }
    return cpc_match_not(in0_ptr, cert_ptr, l2, q);
  }
  if (opc >= CPC_STEP_CNF_XOR_POS1 && opc <= CPC_STEP_CNF_XOR_NEG2) {
    u32 f = (opc <= CPC_STEP_CNF_XOR_POS2) ? cpc_unwrap_not(in0_ptr, cert_ptr, l0) : l0;
    if (f == CPC_NONE_ID) {
      return 0ULL;
    }
    u64 pq = cpc_bin_children(in0_ptr, cert_ptr, f, CPC_OP_XOR);
    if (pq == CPC_BAD_NAT) {
      return 0ULL;
    }
    u32 p = (u32)pq;
    u32 q = (u32)(pq >> 32ULL);
    if (opc == CPC_STEP_CNF_XOR_POS1) {
      return (l1 == p && l2 == q) ? 1ULL : 0ULL;
    }
    if (opc == CPC_STEP_CNF_XOR_POS2) {
      if (cpc_match_not(in0_ptr, cert_ptr, l1, p) == 0ULL) {
        return 0ULL;
      }
      return cpc_match_not(in0_ptr, cert_ptr, l2, q);
    }
    if (opc == CPC_STEP_CNF_XOR_NEG1) {
      if (l2 != q) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l1, p);
    }
    if (l1 != p) { return 0ULL; }
    return cpc_match_not(in0_ptr, cert_ptr, l2, q);
  }
  if (opc >= CPC_STEP_CNF_ITE_POS1 && opc <= CPC_STEP_CNF_ITE_NEG3) {
    u32 f = (opc <= CPC_STEP_CNF_ITE_POS3) ? cpc_unwrap_not(in0_ptr, cert_ptr, l0) : l0;
    if (f == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, f);
    if (nr->op_ar != (CPC_OP_ITE | (CPC_AR_POOLED << 16u)) || nr->a1 != 3u) {
      return 0ULL;
    }
    u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, f);
    u32 c = cpc_rd_u32(pbase, (u64)nr->a0);
    u32 t = cpc_rd_u32(pbase, (u64)nr->a0 + 1ULL);
    u32 e = cpc_rd_u32(pbase, (u64)nr->a0 + 2ULL);
    if (opc == CPC_STEP_CNF_ITE_POS1) {
      if (l2 != t) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l1, c);
    }
    if (opc == CPC_STEP_CNF_ITE_POS2) {
      return (l1 == c && l2 == e) ? 1ULL : 0ULL;
    }
    if (opc == CPC_STEP_CNF_ITE_POS3) {
      return (l1 == t && l2 == e) ? 1ULL : 0ULL;
    }
    if (opc == CPC_STEP_CNF_ITE_NEG1) {
      if (cpc_match_not(in0_ptr, cert_ptr, l1, c) == 0ULL) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l2, t);
    }
    if (opc == CPC_STEP_CNF_ITE_NEG2) {
      if (l1 != c) { return 0ULL; }
      return cpc_match_not(in0_ptr, cert_ptr, l2, e);
    }
    if (cpc_match_not(in0_ptr, cert_ptr, l1, t) == 0ULL) { return 0ULL; }
    return cpc_match_not(in0_ptr, cert_ptr, l2, e);
  }
  return 0ULL;
}

u64 cpc_check_tseitin_nary(u64 in0_ptr, u64 cert_ptr, u32 opc, u32 concl) {
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar != (CPC_OP_OR | (CPC_AR_POOLED << 16u)) || cnr->a1 < 2u) {
    return 0ULL;
  }
  u64 cpbase = cpc_node_pool_base(in0_ptr, cert_ptr, concl);
  u32 cpo = cnr->a0;
  u32 clen = cnr->a1;
  u32 l0 = cpc_rd_u32(cpbase, (u64)cpo);
  if (opc == CPC_STEP_CNF_AND_NEG) {
    const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, l0);
    if (anr->op_ar != (CPC_OP_AND | (CPC_AR_POOLED << 16u))) {
      return 0ULL;
    }
    if ((u64)clen != (u64)anr->a1 + 1ULL) {
      return 0ULL;
    }
    u64 apbase = cpc_node_pool_base(in0_ptr, cert_ptr, l0);
    u32 k = 0u;
    while (k < anr->a1) {
      u32 pk = cpc_rd_u32(apbase, (u64)anr->a0 + (u64)k);
      u32 lk = cpc_rd_u32(cpbase, (u64)cpo + 1ULL + (u64)k);
      if (cpc_match_not(in0_ptr, cert_ptr, lk, pk) == 0ULL) {
        return 0ULL;
      }
      k = k + 1u;
    }
    return 1ULL;
  }
  if (opc == CPC_STEP_CNF_OR_POS) {
    u32 o = cpc_unwrap_not(in0_ptr, cert_ptr, l0);
    if (o == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *onr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, o);
    if (onr->op_ar != (CPC_OP_OR | (CPC_AR_POOLED << 16u))) {
      return 0ULL;
    }
    if ((u64)clen != (u64)onr->a1 + 1ULL) {
      return 0ULL;
    }
    u64 opbase = cpc_node_pool_base(in0_ptr, cert_ptr, o);
    u32 k = 0u;
    while (k < onr->a1) {
      u32 pk = cpc_rd_u32(opbase, (u64)onr->a0 + (u64)k);
      u32 lk = cpc_rd_u32(cpbase, (u64)cpo + 1ULL + (u64)k);
      if (lk != pk) {
        return 0ULL;
      }
      k = k + 1u;
    }
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_tseitin(u64 work_ptr, u64 step_base, u64 pos) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc < CPC_STEP_CNF_AND_POS || opc > CPC_STEP_CNF_ITE_NEG3) {
    return 0ULL;
  }
  /* O(1) premise-driven cnfAndPos projection: (p_0 && ... && p_{k-1}) |- p_j. */
  if (opc == CPC_STEP_CNF_AND_POS && np == 1u && (na == 1u || na == 2u)) {
    const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
    u32 prem0 = cpc_rd_u32(step_base, pos + 4ULL);
    u32 a_tid = fact_arr[prem0];
    u32 c_idx = 0u;
    if (na == 1u) {
      c_idx = cpc_rd_u32(step_base, pos + 5ULL);
    } else {
      u32 arg_tid = cpc_rd_u32(step_base, pos + 5ULL);
      if (arg_tid != a_tid) {
        return 0ULL;
      }
      c_idx = cpc_rd_u32(step_base, pos + 6ULL);
    }
    const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, a_tid);
    u32 aop = anr->op_ar & 0xFFFFu;
    u32 aar = anr->op_ar >> 16u;
    if (aop != CPC_OP_AND) {
      return 0ULL;
    }
    if (aar == CPC_AR_INLINE2) {
      if (c_idx >= 2u) { return 0ULL; }
      u32 ch = (c_idx == 0u) ? anr->a0 : anr->a1;
      return (ch == concl) ? 1ULL : 0ULL;
    }
    if (aar == CPC_AR_POOLED) {
      if (c_idx >= anr->a1) { return 0ULL; }
      u64 apbase = cpc_node_pool_base(in0_ptr, cert_ptr, a_tid);
      return (cpc_rd_u32(apbase, (u64)anr->a0 + (u64)c_idx) == concl) ? 1ULL : 0ULL;
    }
    return 0ULL;
  }
  /* Clausal tautology forms (n_prem == 0, n_arg == 0 or positional index). */
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  u32 cop = cnr->op_ar & 0xFFFFu;
  u32 car = cnr->op_ar >> 16u;
  if (cop != CPC_OP_OR) {
    return 0ULL;
  }
  if (car == CPC_AR_INLINE2) {
    u32 l0 = cnr->a0;
    u32 l1 = cnr->a1;
    if (cpc_check_tseitin_2lit(in0_ptr, cert_ptr, opc, l0, l1) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *rnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, l1);
    if (rnr->op_ar == (CPC_OP_OR | (CPC_AR_INLINE2 << 16u))) {
      u64 packed = (u64)rnr->a0 | ((u64)rnr->a1 << 32ULL);
      return cpc_check_tseitin_3lit(in0_ptr, cert_ptr, opc, l0, packed);
    }
    return 0ULL;
  }
  if (car == CPC_AR_POOLED) {
    u64 cpbase = cpc_node_pool_base(in0_ptr, cert_ptr, concl);
    u32 cpo = cnr->a0;
    u32 clen = cnr->a1;
    if (clen == 2u) {
      u32 l0 = cpc_rd_u32(cpbase, (u64)cpo);
      u32 l1 = cpc_rd_u32(cpbase, (u64)cpo + 1ULL);
      return cpc_check_tseitin_2lit(in0_ptr, cert_ptr, opc, l0, l1);
    }
    if (clen == 3u) {
      u32 l0 = cpc_rd_u32(cpbase, (u64)cpo);
      u32 l1 = cpc_rd_u32(cpbase, (u64)cpo + 1ULL);
      u32 l2 = cpc_rd_u32(cpbase, (u64)cpo + 2ULL);
      u64 packed = (u64)l1 | ((u64)l2 << 32ULL);
      if (cpc_check_tseitin_3lit(in0_ptr, cert_ptr, opc, l0, packed) == 1ULL) {
        return 1ULL;
      }
    }
    return cpc_check_tseitin_nary(in0_ptr, cert_ptr, opc, concl);
  }
  return 0ULL;
}

/* Returns 1 + sel_word_off in PROB.DT if (sort_id, ctor_sym) is declared, else 0. */
u64 cpc_dt_find_ctor(u64 in0_ptr, u32 sort_id, u32 ctor_sym) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
  u64 n_dt = (u64)ph->n_dt;
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u32 dsid = cpc_rd_u32(dt_base, pos);
    u32 nc = cpc_rd_u32(dt_base, pos + 1ULL);
    pos = pos + 2ULL;
    u32 c = 0u;
    while (c < nc) {
      u32 csym = cpc_rd_u32(dt_base, pos);
      u32 ns = cpc_rd_u32(dt_base, pos + 1ULL);
      if (dsid == sort_id && csym == ctor_sym) {
        return pos + 3ULL;
      }
      pos = pos + 2ULL + (u64)ns;
      c = c + 1u;
    }
  }
  return 0ULL;
}

u64 cpc_dt_find_pair(u64 in0_ptr, u32 sort_id, u32 c1, u32 c2) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
  u64 n_dt = (u64)ph->n_dt;
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u32 dsid = cpc_rd_u32(dt_base, pos);
    u32 nc = cpc_rd_u32(dt_base, pos + 1ULL);
    pos = pos + 2ULL;
    u32 f1 = 0u;
    u32 f2 = 0u;
    u32 c = 0u;
    while (c < nc) {
      u32 csym = cpc_rd_u32(dt_base, pos);
      u32 ns = cpc_rd_u32(dt_base, pos + 1ULL);
      if (dsid == sort_id) {
        if (csym == c1) { f1 = 1u; }
        if (csym == c2) { f2 = 1u; }
      }
      pos = pos + 2ULL + (u64)ns;
      c = c + 1u;
    }
    if (f1 == 1u && f2 == 1u) {
      return 1ULL;
    }
  }
  return 0ULL;
}

u32 cpc_dt_term_ctor(u64 in0_ptr, u64 cert_ptr, u32 tid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  u32 csym = CPC_NONE_ID;
  if (ar == CPC_AR_SYM_REF && op == CPC_OP_SYM_REF && nr->a1 == 0u) {
    csym = nr->a0;
  } else if (ar == CPC_AR_SYM_APP && op == CPC_OP_SYM_APP && nr->a1 >= 2u) {
    u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
    csym = cpc_rd_u32(pbase, (u64)nr->a0);
  } else {
    return CPC_NONE_ID;
  }
  if (csym >= ph->n_syms) {
    return CPC_NONE_ID;
  }
  const CpcSymRec *yr = (const CpcSymRec *)(in0_ptr + CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)csym) << 4ULL));
  if ((yr->kind_arity & 0xFFu) != CPC_SYM_CTOR) {
    return CPC_NONE_ID;
  }
  return csym;
}

u64 cpc_check_dt_split(u64 in0_ptr, u64 cert_ptr, u32 concl) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
  u64 n_dt = (u64)ph->n_dt;
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  u32 cop = cnr->op_ar & 0xFFFFu;
  u32 car = cnr->op_ar >> 16u;
  u32 want_test = CPC_OP_DT_TESTER | (CPC_AR_INLINE2 << 16u);
  u32 clen = 0u;
  u32 t0 = CPC_NONE_ID;
  u64 cpbase = 0ULL;
  if (cnr->op_ar == want_test) {
    clen = 1u;
    t0 = concl;
  } else if (cop == CPC_OP_OR && car == CPC_AR_INLINE2) {
    clen = 2u;
    t0 = cnr->a0;
  } else if (cop == CPC_OP_OR && car == CPC_AR_POOLED && cnr->a1 >= 2u) {
    clen = cnr->a1;
    cpbase = cpc_node_pool_base(in0_ptr, cert_ptr, concl);
    t0 = cpc_rd_u32(cpbase, (u64)cnr->a0);
  } else {
    return 0ULL;
  }
  const CpcNodeRec *t0nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t0);
  if (t0nr->op_ar != want_test) {
    return 0ULL;
  }
  u32 x_tid = t0nr->a1;
  const CpcNodeRec *xnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, x_tid);
  u32 x_sid = xnr->sort_id;
  u64 pos = 0ULL;
  while (pos < n_dt) {
    u32 dsid = cpc_rd_u32(dt_base, pos);
    u32 nc = cpc_rd_u32(dt_base, pos + 1ULL);
    pos = pos + 2ULL;
    if (dsid == x_sid && nc == clen) {
      u32 ok = 1u;
      u32 c = 0u;
      while (c < nc) {
        u32 csym = cpc_rd_u32(dt_base, pos);
        u32 ns = cpc_rd_u32(dt_base, pos + 1ULL);
        u32 lc = concl;
        if (clen == 2u && car == CPC_AR_INLINE2) {
          lc = (c == 0u) ? cnr->a0 : cnr->a1;
        } else if (clen >= 2u) {
          lc = cpc_rd_u32(cpbase, (u64)cnr->a0 + (u64)c);
        }
        const CpcNodeRec *lnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, lc);
        if (lnr->op_ar != want_test || lnr->a0 != csym || lnr->a1 != x_tid) {
          ok = 0u;
        }
        pos = pos + 2ULL + (u64)ns;
        c = c + 1u;
      }
      if (ok == 1u) {
        return 1ULL;
      }
    } else {
      u32 c = 0u;
      while (c < nc) {
        u32 ns = cpc_rd_u32(dt_base, pos + 1ULL);
        pos = pos + 2ULL + (u64)ns;
        c = c + 1u;
      }
    }
  }
  return 0ULL;
}

u64 cpc_check_dt_core(u64 in0_ptr, u64 cert_ptr, u32 opc, u32 concl) {
  u32 want_eq = CPC_OP_EQ | (CPC_AR_INLINE2 << 16u);
  u32 want_app = CPC_OP_SYM_APP | (CPC_AR_SYM_APP << 16u);
  u32 want_test = CPC_OP_DT_TESTER | (CPC_AR_INLINE2 << 16u);
  if (opc == CPC_STEP_DT_CLASH) {
    u32 eq_tid = cpc_unwrap_not(in0_ptr, cert_ptr, concl);
    if (eq_tid == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *enr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
    if (enr->op_ar != want_eq) {
      return 0ULL;
    }
    u32 t1 = enr->a0;
    u32 t2 = enr->a1;
    if ((cpc_node_spack(in0_ptr, cert_ptr, t1) >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    const CpcNodeRec *nr1 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t1);
    u32 c1 = cpc_dt_term_ctor(in0_ptr, cert_ptr, t1);
    u32 c2 = cpc_dt_term_ctor(in0_ptr, cert_ptr, t2);
    if (c1 == CPC_NONE_ID || c2 == CPC_NONE_ID || c1 == c2) {
      return 0ULL;
    }
    return cpc_dt_find_pair(in0_ptr, nr1->sort_id, c1, c2);
  }
  if (opc == CPC_STEP_DT_INJECTIVE) {
    u64 l01 = cpc_bin_children(in0_ptr, cert_ptr, concl, CPC_OP_OR);
    if (l01 == CPC_BAD_NAT) {
      return 0ULL;
    }
    u32 eq_top = cpc_unwrap_not(in0_ptr, cert_ptr, (u32)l01);
    u32 eq_arg = (u32)(l01 >> 32ULL);
    if (eq_top == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *tnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_top);
    const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_arg);
    if (tnr->op_ar != want_eq || anr->op_ar != want_eq) {
      return 0ULL;
    }
    u32 t1 = tnr->a0;
    u32 t2 = tnr->a1;
    if ((cpc_node_spack(in0_ptr, cert_ptr, t1) >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    const CpcNodeRec *r1 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t1);
    const CpcNodeRec *r2 = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, t2);
    if (r1->op_ar != want_app || r2->op_ar != want_app || r1->a1 != r2->a1 || r1->a1 < 2u) {
      return 0ULL;
    }
    u64 pb1 = cpc_node_pool_base(in0_ptr, cert_ptr, t1);
    u64 pb2 = cpc_node_pool_base(in0_ptr, cert_ptr, t2);
    u32 csym = cpc_rd_u32(pb1, (u64)r1->a0);
    if (csym != cpc_rd_u32(pb2, (u64)r2->a0)) {
      return 0ULL;
    }
    if (cpc_dt_find_ctor(in0_ptr, r1->sort_id, csym) == 0ULL) {
      return 0ULL;
    }
    u32 k = 1u;
    while (k < r1->a1) {
      if (cpc_rd_u32(pb1, (u64)r1->a0 + (u64)k) == anr->a0 &&
          cpc_rd_u32(pb2, (u64)r2->a0 + (u64)k) == anr->a1) {
        return 1ULL;
      }
      k = k + 1u;
    }
    return 0ULL;
  }
  if (opc == CPC_STEP_DT_COLLAPSE_SEL) {
    const CpcNodeRec *enr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
    if (enr->op_ar != want_eq) {
      return 0ULL;
    }
    const CpcNodeRec *lnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, enr->a0);
    if (lnr->op_ar != want_app || lnr->a1 != 2u) {
      return 0ULL;
    }
    u64 lpb = cpc_node_pool_base(in0_ptr, cert_ptr, enr->a0);
    u32 sel_sym = cpc_rd_u32(lpb, (u64)lnr->a0);
    u32 app_tid = cpc_rd_u32(lpb, (u64)lnr->a0 + 1ULL);
    const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, app_tid);
    if (anr->op_ar != want_app || anr->a1 < 2u) {
      return 0ULL;
    }
    if ((cpc_node_spack(in0_ptr, cert_ptr, app_tid) >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    u64 apb = cpc_node_pool_base(in0_ptr, cert_ptr, app_tid);
    u32 csym = cpc_rd_u32(apb, (u64)anr->a0);
    u64 sel_pos1 = cpc_dt_find_ctor(in0_ptr, anr->sort_id, csym);
    if (sel_pos1 == 0ULL) {
      return 0ULL;
    }
    u64 sel_pos = sel_pos1 - 1ULL;
    u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
    u32 ns = cpc_rd_u32(dt_base, sel_pos - 1ULL);
    u32 j = 0u;
    while (j < ns && j + 1u < anr->a1) {
      if (cpc_rd_u32(dt_base, sel_pos + (u64)j) == sel_sym &&
          cpc_rd_u32(apb, (u64)anr->a0 + 1ULL + (u64)j) == enr->a1) {
        return 1ULL;
      }
      j = j + 1u;
    }
    return 0ULL;
  }
  if (opc == CPC_STEP_DT_COLLAPSE_TEST) {
    u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, concl);
    u32 is_neg = (inner != CPC_NONE_ID) ? 1u : 0u;
    u32 test_tid = (is_neg == 1u) ? inner : concl;
    const CpcNodeRec *tnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, test_tid);
    if (tnr->op_ar != want_test) {
      return 0ULL;
    }
    u32 want_c = tnr->a0;
    u32 arg_tid = tnr->a1;
    if ((cpc_node_spack(in0_ptr, cert_ptr, arg_tid) >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    const CpcNodeRec *anr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, arg_tid);
    u32 got_c = cpc_dt_term_ctor(in0_ptr, cert_ptr, arg_tid);
    if (got_c == CPC_NONE_ID) {
      return 0ULL;
    }
    if (is_neg == 0u) {
      if (want_c != got_c) { return 0ULL; }
      return (cpc_dt_find_ctor(in0_ptr, anr->sort_id, want_c) != 0ULL) ? 1ULL : 0ULL;
    }
    if (want_c == got_c) {
      return 0ULL;
    }
    return cpc_dt_find_pair(in0_ptr, anr->sort_id, want_c, got_c);
  }
  if (opc == CPC_STEP_DT_CONS_EQ) {
    u64 l01 = cpc_bin_children(in0_ptr, cert_ptr, concl, CPC_OP_OR);
    if (l01 == CPC_BAD_NAT) {
      return 0ULL;
    }
    u32 test_tid = cpc_unwrap_not(in0_ptr, cert_ptr, (u32)l01);
    if (test_tid == CPC_NONE_ID) {
      return 0ULL;
    }
    const CpcNodeRec *tnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, test_tid);
    if (tnr->op_ar != want_test) {
      return 0ULL;
    }
    u32 csym = tnr->a0;
    u32 x_tid = tnr->a1;
    const CpcNodeRec *enr =
      (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, (u32)(l01 >> 32ULL));
    if (enr->op_ar != want_eq || enr->a0 != x_tid) {
      return 0ULL;
    }
    u32 rhs_tid = enr->a1;
    const CpcNodeRec *xnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, x_tid);
    u64 sel_pos1 = cpc_dt_find_ctor(in0_ptr, xnr->sort_id, csym);
    if (sel_pos1 == 0ULL) {
      return 0ULL;
    }
    u64 sel_pos = sel_pos1 - 1ULL;
    u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
    u32 ns = cpc_rd_u32(dt_base, sel_pos - 1ULL);
    const CpcNodeRec *rnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, rhs_tid);
    if (ns == 0u) {
      return (rnr->op_ar == (CPC_OP_SYM_REF | (CPC_AR_SYM_REF << 16u)) &&
              rnr->a0 == csym && rnr->a1 == 0u) ? 1ULL : 0ULL;
    }
    if (rnr->op_ar != want_app || (u64)rnr->a1 != (u64)ns + 1ULL) {
      return 0ULL;
    }
    u64 rpb = cpc_node_pool_base(in0_ptr, cert_ptr, rhs_tid);
    if (cpc_rd_u32(rpb, (u64)rnr->a0) != csym) {
      return 0ULL;
    }
    u32 j = 0u;
    while (j < ns) {
      u32 arg_j = cpc_rd_u32(rpb, (u64)rnr->a0 + 1ULL + (u64)j);
      const CpcNodeRec *jnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, arg_j);
      if (jnr->op_ar != want_app || jnr->a1 != 2u) {
        return 0ULL;
      }
      u64 jpb = cpc_node_pool_base(in0_ptr, cert_ptr, arg_j);
      if (cpc_rd_u32(jpb, (u64)jnr->a0) != cpc_rd_u32(dt_base, sel_pos + (u64)j) ||
          cpc_rd_u32(jpb, (u64)jnr->a0 + 1ULL) != x_tid) {
        return 0ULL;
      }
      j = j + 1u;
    }
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_dt_cycle(u64 work_ptr, u64 step_base, u64 pos, u32 concl) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u32 eq_tid = cpc_unwrap_not(in0_ptr, cert_ptr, concl);
  if (eq_tid == CPC_NONE_ID) {
    return 0ULL;
  }
  const CpcNodeRec *enr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
  if (enr->op_ar != (CPC_OP_EQ | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (na < 2u) {
    return 0ULL;
  }
  u64 args_idx = pos + 4ULL + (u64)np;
  if (cpc_rd_u32(step_base, args_idx) != enr->a0 ||
      cpc_rd_u32(step_base, args_idx + (u64)na - 1ULL) != enr->a1) {
    return 0ULL;
  }
  u32 want_app = CPC_OP_SYM_APP | (CPC_AR_SYM_APP << 16u);
  u32 r = 0u;
  while (r + 1u < na) {
    u32 sub_tid = cpc_rd_u32(step_base, args_idx + (u64)r);
    u32 par_tid = cpc_rd_u32(step_base, args_idx + (u64)r + 1ULL);
    if (sub_tid >= st->total_nodes || par_tid >= st->total_nodes) {
      return 0ULL;
    }
    if ((cpc_node_spack(in0_ptr, cert_ptr, sub_tid) >> 32ULL) != CPC_SPACK_DT_TAG ||
        (cpc_node_spack(in0_ptr, cert_ptr, par_tid) >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    const CpcNodeRec *pnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, par_tid);
    if (pnr->op_ar != want_app || pnr->a1 < 2u) {
      return 0ULL;
    }
    u64 ppb = cpc_node_pool_base(in0_ptr, cert_ptr, par_tid);
    u32 csym = cpc_rd_u32(ppb, (u64)pnr->a0);
    if (cpc_dt_find_ctor(in0_ptr, pnr->sort_id, csym) == 0ULL) {
      return 0ULL;
    }
    u32 found = 0u;
    u32 k = 1u;
    while (k < pnr->a1) {
      if (cpc_rd_u32(ppb, (u64)pnr->a0 + (u64)k) == sub_tid) {
        found = 1u;
      }
      k = k + 1u;
    }
    if (found == 0u) {
      return 0ULL;
    }
    r = r + 1u;
  }
  return 1ULL;
}

u64 cpc_term_is_closed(u64 work_ptr, u32 root_tid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 rem = st->work_len - st->scratch_off;
  u64 cap = rem >> 2ULL;
  if (cap < 8ULL) {
    return 0ULL;
  }
  u32 *stk = (u32 *)(work_ptr + st->scratch_off);
  stk[0] = root_tid;
  u64 sp = 1ULL;
  u64 budget = ((u64)st->total_nodes << 3ULL) + 64ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u32 tid = stk[sp];
    if (cpc_node_is_var_sym(in0_ptr, cert_ptr, tid) != 0ULL) {
      return 0ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op == CPC_OP_FORALL || op == CPC_OP_EXISTS) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE1) {
      if (sp >= cap) { return 0ULL; }
      stk[sp] = nr->a0;
      sp = sp + 1ULL;
    } else if (ar == CPC_AR_INLINE2) {
      if (op == CPC_OP_DT_TESTER) {
        if (sp >= cap) { return 0ULL; }
        stk[sp] = nr->a1;
        sp = sp + 1ULL;
      } else {
        if (sp + 2ULL > cap) { return 0ULL; }
        stk[sp] = nr->a0;
        stk[sp + 1ULL] = nr->a1;
        sp = sp + 2ULL;
      }
    } else if (ar == CPC_AR_SYM_APP) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      u32 k = 1u;
      while (k < nr->a1) {
        if (sp >= cap) { return 0ULL; }
        stk[sp] = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        sp = sp + 1ULL;
        k = k + 1u;
      }
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      u32 start_k = (op == CPC_OP_DT_UPDATER) ? 1u : 0u;
      u32 k = start_k;
      while (k < nr->a1) {
        if (sp >= cap) { return 0ULL; }
        stk[sp] = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        sp = sp + 1ULL;
        k = k + 1u;
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}

u64 cpc_check_subst_iter(u64 work_ptr, u32 q_tid, u32 inst_tid,
                         u64 step_base, u64 targs_idx) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *qnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, q_tid);
  u32 nv = qnr->a1 - 1u;
  u64 qpbase = cpc_node_pool_base(in0_ptr, cert_ptr, q_tid);
  u32 bpo = qnr->a0;
  u32 body_tid = cpc_rd_u32(qpbase, (u64)bpo + (u64)nv);
  u32 k = 0u;
  while (k < nv) {
    u32 vtid = cpc_rd_u32(qpbase, (u64)bpo + (u64)k);
    const CpcNodeRec *vnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, vtid);
    u32 vk = vnr->a0;
    u32 tk = cpc_rd_u32(step_base, targs_idx + (u64)k);
    if (tk >= st->total_nodes) {
      return 0ULL;
    }
    const CpcNodeRec *tnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tk);
    u64 tk_sp = cpc_node_spack(in0_ptr, cert_ptr, tk);
    if (tk_sp != cpc_node_spack(in0_ptr, cert_ptr, vtid)) {
      return 0ULL;
    }
    if ((tk_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && tnr->sort_id != vnr->sort_id) {
      return 0ULL;
    }
    if (cpc_term_is_closed(work_ptr, tk) == 0ULL) {
      return 0ULL;
    }
    u32 j = 0u;
    while (j < k) {
      u32 jtid = cpc_rd_u32(qpbase, (u64)bpo + (u64)j);
      const CpcNodeRec *jnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, jtid);
      if (jnr->a0 == vk) {
        return 0ULL;
      }
      j = j + 1u;
    }
    k = k + 1u;
  }
  u64 rem = st->work_len - st->scratch_off;
  u64 cap = rem >> 3ULL;
  if (cap < 4ULL) {
    return 0ULL;
  }
  u32 *stk = (u32 *)(work_ptr + st->scratch_off);
  stk[0] = body_tid;
  stk[1] = inst_tid;
  u64 sp = 1ULL;
  u64 budget = ((u64)st->total_nodes << 3ULL) + 64ULL;
  while (sp > 0ULL && budget > 0ULL) {
    budget = budget - 1ULL;
    sp = sp - 1ULL;
    u32 u = stk[sp << 1ULL];
    u32 w = stk[(sp << 1ULL) + 1ULL];
    const CpcNodeRec *unr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, u);
    u32 uop = unr->op_ar & 0xFFFFu;
    u32 uar = unr->op_ar >> 16u;
    if (cpc_node_is_var_sym(in0_ptr, cert_ptr, u) != 0ULL) {
      u32 usym = unr->a0;
      u32 found = 0u;
      u32 idx = 0u;
      while (idx < nv) {
        u32 btid = cpc_rd_u32(qpbase, (u64)bpo + (u64)idx);
        const CpcNodeRec *bnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, btid);
        if (bnr->a0 == usym) {
          u32 want = cpc_rd_u32(step_base, targs_idx + (u64)idx);
          if (w != want) {
            return 0ULL;
          }
          found = 1u;
        }
        idx = idx + 1u;
      }
      if (found == 0u && u != w) {
        return 0ULL;
      }
    } else if (uar == CPC_AR_SYM_REF || uar == CPC_AR_INLINE0 || uar == CPC_AR_LITERAL) {
      if (u != w) {
        return 0ULL;
      }
    } else {
      const CpcNodeRec *wnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, w);
      u64 w_sp = cpc_node_spack(in0_ptr, cert_ptr, w);
      if (wnr->op_ar != unr->op_ar || w_sp != cpc_node_spack(in0_ptr, cert_ptr, u)) {
        return 0ULL;
      }
      if ((w_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && wnr->sort_id != unr->sort_id) {
        return 0ULL;
      }
      if (uar == CPC_AR_INLINE1) {
        if (unr->a1 != wnr->a1 || sp >= cap) {
          return 0ULL;
        }
        stk[sp << 1ULL] = unr->a0;
        stk[(sp << 1ULL) + 1ULL] = wnr->a0;
        sp = sp + 1ULL;
      } else if (uar == CPC_AR_INLINE2) {
        if (uop == CPC_OP_DT_TESTER) {
          if (unr->a0 != wnr->a0 || sp >= cap) {
            return 0ULL;
          }
          stk[sp << 1ULL] = unr->a1;
          stk[(sp << 1ULL) + 1ULL] = wnr->a1;
          sp = sp + 1ULL;
        } else {
          if (sp + 2ULL > cap) {
            return 0ULL;
          }
          stk[sp << 1ULL] = unr->a0;
          stk[(sp << 1ULL) + 1ULL] = wnr->a0;
          stk[(sp + 1ULL) << 1ULL] = unr->a1;
          stk[((sp + 1ULL) << 1ULL) + 1ULL] = wnr->a1;
          sp = sp + 2ULL;
        }
      } else if (uar == CPC_AR_SYM_APP) {
        u64 upb = cpc_node_pool_base(in0_ptr, cert_ptr, u);
        u64 wpb = cpc_node_pool_base(in0_ptr, cert_ptr, w);
        if (unr->a1 != wnr->a1 || unr->a1 < 2u ||
            cpc_rd_u32(upb, (u64)unr->a0) != cpc_rd_u32(wpb, (u64)wnr->a0)) {
          return 0ULL;
        }
        u32 ci = 1u;
        while (ci < unr->a1) {
          if (sp >= cap) {
            return 0ULL;
          }
          stk[sp << 1ULL] = cpc_rd_u32(upb, (u64)unr->a0 + (u64)ci);
          stk[(sp << 1ULL) + 1ULL] = cpc_rd_u32(wpb, (u64)wnr->a0 + (u64)ci);
          sp = sp + 1ULL;
          ci = ci + 1u;
        }
      } else if (uar == CPC_AR_POOLED && uop != CPC_OP_FORALL && uop != CPC_OP_EXISTS) {
        u64 upb = cpc_node_pool_base(in0_ptr, cert_ptr, u);
        u64 wpb = cpc_node_pool_base(in0_ptr, cert_ptr, w);
        if (unr->a1 != wnr->a1) {
          return 0ULL;
        }
        u32 start_ci = 0u;
        if (uop == CPC_OP_DT_UPDATER) {
          if (cpc_rd_u32(upb, (u64)unr->a0) != cpc_rd_u32(wpb, (u64)wnr->a0)) {
            return 0ULL;
          }
          start_ci = 1u;
        }
        u32 ci = start_ci;
        while (ci < unr->a1) {
          if (sp >= cap) {
            return 0ULL;
          }
          stk[sp << 1ULL] = cpc_rd_u32(upb, (u64)unr->a0 + (u64)ci);
          stk[(sp << 1ULL) + 1ULL] = cpc_rd_u32(wpb, (u64)wnr->a0 + (u64)ci);
          sp = sp + 1ULL;
          ci = ci + 1u;
        }
      } else {
        return 0ULL;
      }
    }
  }
  return (sp == 0ULL) ? 1ULL : 0ULL;
}

u64 cpc_check_dt_quant(u64 work_ptr, u64 step_base, u64 pos) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc == CPC_STEP_DT_SPLIT || opc == CPC_STEP_DT_TESTER_SPLIT) {
    return cpc_check_dt_split(in0_ptr, cert_ptr, concl);
  }
  if (opc == CPC_STEP_DT_CLASH || opc == CPC_STEP_DT_INJECTIVE ||
      opc == CPC_STEP_DT_COLLAPSE_SEL || opc == CPC_STEP_DT_COLLAPSE_TEST ||
      opc == CPC_STEP_DT_CONS_EQ) {
    return cpc_check_dt_core(in0_ptr, cert_ptr, opc, concl);
  }
  if (opc == CPC_STEP_DT_CYCLE) {
    return cpc_check_dt_cycle(work_ptr, step_base, pos, concl);
  }
  if (opc == CPC_STEP_INSTANTIATE) {
    if (np == 1u) {
      const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
      u32 prem0 = cpc_rd_u32(step_base, pos + 4ULL);
      u32 q_tid = fact_arr[prem0];
      const CpcNodeRec *qnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, q_tid);
      if (qnr->op_ar != (CPC_OP_FORALL | (CPC_AR_POOLED << 16u)) || qnr->a1 < 2u) {
        return 0ULL;
      }
      u32 nv = qnr->a1 - 1u;
      if (na == nv) {
        return cpc_check_subst_iter(work_ptr, q_tid, concl, step_base, pos + 5ULL);
      }
      if (na == qnr->a1 && cpc_rd_u32(step_base, pos + 5ULL) == q_tid) {
        return cpc_check_subst_iter(work_ptr, q_tid, concl, step_base, pos + 6ULL);
      }
      return 0ULL;
    }
    if (np != 0u || na < 2u) {
      return 0ULL;
    }
    u64 l01 = cpc_bin_children(in0_ptr, cert_ptr, concl, CPC_OP_OR);
    if (l01 == CPC_BAD_NAT) {
      return 0ULL;
    }
    u32 q_tid = cpc_unwrap_not(in0_ptr, cert_ptr, (u32)l01);
    u32 inst_tid = (u32)(l01 >> 32ULL);
    if (q_tid == CPC_NONE_ID || q_tid != cpc_rd_u32(step_base, pos + 4ULL)) {
      return 0ULL;
    }
    const CpcNodeRec *qnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, q_tid);
    if (qnr->op_ar != (CPC_OP_FORALL | (CPC_AR_POOLED << 16u)) || qnr->a1 != na) {
      return 0ULL;
    }
    return cpc_check_subst_iter(work_ptr, q_tid, inst_tid, step_base, pos + 5ULL);
  }
  if (opc == CPC_STEP_SKOLEMIZE || opc == CPC_STEP_SKOLEM_INTRO) {
    if (np != 0u || na < 2u) {
      return 0ULL;
    }
    u64 l01 = cpc_bin_children(in0_ptr, cert_ptr, concl, CPC_OP_OR);
    if (l01 == CPC_BAD_NAT) {
      return 0ULL;
    }
    u32 inst_tid = cpc_unwrap_not(in0_ptr, cert_ptr, (u32)l01);
    u32 q_tid = (u32)(l01 >> 32ULL);
    if (inst_tid == CPC_NONE_ID || q_tid != cpc_rd_u32(step_base, pos + 4ULL)) {
      return 0ULL;
    }
    const CpcNodeRec *qnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, q_tid);
    if (qnr->op_ar != (CPC_OP_EXISTS | (CPC_AR_POOLED << 16u)) || qnr->a1 != na) {
      return 0ULL;
    }
    return cpc_check_subst_iter(work_ptr, q_tid, inst_tid, step_base, pos + 5ULL);
  }
  return 0ULL;
}
"

theorem cpcRulesFns_wf : ∀ f ∈ cpc_rules_fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
