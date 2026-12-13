/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.CdclCore
public import LeanQbe.T.Examples.Sundance.Src.CdclTBase
public import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Examples.Sundance.Src.CdclCore
meta import LeanQbe.T.Examples.Sundance.Src.CdclTBase
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit

/-!
# `Sundance.Src.CdclTLira`: Nelson-Oppen LIRA Theory Adapter & CPCP/Model Bridge for `CdclT`

Data-pure `C0++` arithmetic theory-combination layer plugging `LraSimplex`, `LiraTableau`,
`LiraBb`, and `FarkasEmit` directly into `CdclT` (`CdclCore` IPASIR-UP):
- Affine `BigRat` linearizer (`cdclt_linearize_one`, `cdclt_encode_arith_atom`,
  `cdclt_sync_arith_eq_vars`) supporting `Int`/`Real` arithmetic, `to_real`/`to_int`/`is_int`,
  `abs`, constant `div`/`mod`, and shared UF/Array/ITE arithmetic terms.
- Certified `STEP_SUB_LFK` / `STEP_SUB_LIA` conflict & branch-and-bound leaf emitter
  (`cdclt_record_lira_conflict`), Nelson-Oppen interface equality / trichotomy propagator
  (`cdclt_lira_check_model`), and `kind = 5` / `LRMD` rational model exporter.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_lira_a "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

bool cdclt_lira_init_tables(CdclTState * st, u32 cap_dag, u32 cap_vars, u32 cap_syms) {
  if (st->lira_ctx == 0ULL) { return true; }
  st->bi_pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(st->lira_ctx));
  if (st->bi_pool == nullptr) { return false; }
  u32 cat = (cap_dag < 256u) ? 256u : cap_dag;
  u32 cls = (cap_dag < 1024u) ? 1024u : cap_dag;
  st->aff_ready = st->arena.alloc_bytes(cap_dag, 1ULL);
  st->aff = reinterpret_cast<CdAffForm *>(
      st->arena.alloc_bytes(static_cast<u64>(cap_dag) * sizeof(CdAffForm), 8ULL));
  st->tid_to_lvar = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->to_int_lvar = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cap_dag * 4ULL, 4ULL));
  st->sym_to_lvar = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_syms + 2u) * 4ULL, 4ULL));
  st->var_pos_hyp = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 2u) * 4ULL, 4ULL));
  st->var_neg_hyp = reinterpret_cast<u32 *>(st->arena.alloc_bytes((cap_vars + 2u) * 4ULL, 4ULL));
  st->eq_trich_done = st->arena.alloc_bytes(cap_vars + 2u, 1ULL);
  st->aff_terms = reinterpret_cast<CdAffTerm *>(
      st->arena.alloc_bytes(static_cast<u64>(cat) * sizeof(CdAffTerm), 8ULL));
  st->acc_terms = reinterpret_cast<CdAffTerm *>(
      st->arena.alloc_bytes(256ULL * sizeof(CdAffTerm), 8ULL));
  st->lvar_is_int = st->arena.alloc_bytes(1024ULL, 1ULL);
  st->hyp_v_scr = reinterpret_cast<u32 *>(st->arena.alloc_bytes(256ULL * 4ULL, 4ULL));
  st->hyp_b_scr = reinterpret_cast<u64 *>(st->arena.alloc_bytes(256ULL * 8ULL, 8ULL));
  st->hyp_i_scr = reinterpret_cast<i64 *>(st->arena.alloc_bytes(256ULL * 8ULL, 8ULL));
  st->lin_stk = reinterpret_cast<u32 *>(st->arena.alloc_bytes(cls * 4ULL, 4ULL));
  st->cap_lin_stk = cls;
  st->limb_scr = reinterpret_cast<u64 *>(st->arena.alloc_bytes(512ULL * 8ULL, 8ULL));
  if (st->aff_ready == nullptr || st->aff == nullptr || st->tid_to_lvar == nullptr ||
      st->to_int_lvar == nullptr || st->sym_to_lvar == nullptr || st->var_pos_hyp == nullptr ||
      st->var_neg_hyp == nullptr || st->eq_trich_done == nullptr || st->aff_terms == nullptr ||
      st->acc_terms == nullptr || st->lvar_is_int == nullptr || st->hyp_v_scr == nullptr ||
      st->hyp_b_scr == nullptr || st->hyp_i_scr == nullptr || st->lin_stk == nullptr ||
      st->limb_scr == nullptr) {
    return false;
  }
  for (u32 i = 0u; i < cap_dag; i = i + 1u) {
    st->tid_to_lvar[i] = CPC_NONE_ID; st->to_int_lvar[i] = CPC_NONE_ID;
  }
  for (u32 i = 0u; i <= cap_syms + 1u; i = i + 1u) { st->sym_to_lvar[i] = CPC_NONE_ID; }
  for (u32 i = 0u; i <= cap_vars + 1u; i = i + 1u) {
    st->var_pos_hyp[i] = CPC_NONE_ID; st->var_neg_hyp[i] = CPC_NONE_ID;
  }
  st->cap_aff_terms = cat; st->n_aff_terms = 0u; st->cap_acc_terms = 256u; st->acc_len = 0u;
  st->cap_lvars = 1024u; st->n_lvars = 0u; st->cap_hyp_scr = 256u; st->cap_limb_scr = 512u;
  st->br_zero.num = BI_ZERO; st->br_zero.den = BI_ONE;
  st->br_one.num = BI_ONE;   st->br_one.den = BI_ONE;
  st->br_neg1.num = bi_from_i64(st->bi_pool, -1LL); st->br_neg1.den = BI_ONE;
  st->lira_dirty = 1u; st->lira_bound_vars = 0u; st->lira_eg_scrub = 0u;
  return st->br_neg1.num != BI_OOM;
}

static bool cd_ensure_pool(CdclTState * st, u64 min_free) {
  return st->bi_pool != nullptr && sundance_lira_ensure_pool(st->lira_ctx, min_free) != 0u;
}

bool cd_lira_br_op(CdclTState * st, BigRat * out, const BigRat * a, const BigRat * b, u32 op) {
  if (!cd_ensure_pool(st, 256ULL)) { return false; }
  st->br_s[6] = *a; st->br_s[5] = *b;
  u64 rc = (op == 0u) ? br_add(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
         : (op == 1u) ? br_sub(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
         : (op == 2u) ? br_mul(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
                      : br_div(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5]);
  if (rc == 0ULL) {
    if (!cd_ensure_pool(st, 4096ULL)) { return false; }
    rc = (op == 0u) ? br_add(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
       : (op == 1u) ? br_sub(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
       : (op == 2u) ? br_mul(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5])
                    : br_div(st->bi_pool, &st->br_s[7], &st->br_s[6], &st->br_s[5]);
    if (rc == 0ULL) { return false; }
  }
  *out = st->br_s[7]; return true;
}

u32 cdclt_intern_prob_lit(CdclTState * st, u64 val) {
  for (u32 i = 0u; i < st->n_prob_lits; i = i + 1u) {
    if (st->prob_lits[i] == val) { return i; }
  }
  if (st->n_prob_lits >= st->cap_prob_lits) {
    u32 nc = (st->cap_prob_lits < 64u) ? 128u : (st->cap_prob_lits * 2u);
    u64 * nl = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    if (nl == nullptr) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < st->n_prob_lits; i = i + 1u) { nl[i] = st->prob_lits[i]; }
    st->prob_lits = nl; st->cap_prob_lits = nc;
  }
  u32 idx = st->n_prob_lits; st->prob_lits[idx] = val; st->n_prob_lits = idx + 1u;
  return idx;
}

u32 cdclt_mk_int_u64(CdclTState * st, u64 mag, bool neg) {
  if (st->int_sort == CPC_NONE_ID || !cdclt_ensure_dag(st, 4u, 4u)) { return CPC_NONE_ID; }
  if (mag == 0ULL) { return dag_mk_node(st->dag, OP_INT_POS, AR_LITERAL, 0u, 0u, st->int_sort); }
  u32 lo = cdclt_intern_prob_lit(st, mag);
  return (lo == CPC_NONE_ID) ? CPC_NONE_ID
       : dag_mk_node(st->dag, neg ? OP_INT_NEG : OP_INT_POS, AR_LITERAL, lo, 1u, st->int_sort);
}

u32 cdclt_mk_real_small(CdclTState * st, bool neg, u64 num, u64 den) {
  if (st->real_sort == CPC_NONE_ID || den == 0ULL || !cdclt_ensure_dag(st, 4u, 4u)) {
    return CPC_NONE_ID;
  }
  if (num == 0ULL) { return dag_mk_node(st->dag, OP_REAL_LIT, AR_LITERAL, 0u, 0u, st->real_sort); }
  if (st->n_prob_lits + 3u > st->cap_prob_lits) {
    u32 nc = (st->cap_prob_lits < 64u) ? 128u : (st->cap_prob_lits * 2u + 8u);
    u64 * nl = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    if (nl == nullptr) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < st->n_prob_lits; i = i + 1u) { nl[i] = st->prob_lits[i]; }
    st->prob_lits = nl; st->cap_prob_lits = nc;
  }
  u32 lo = st->n_prob_lits;
  st->prob_lits[lo] = 2ULL | (neg ? 1ULL : 0ULL);
  st->prob_lits[lo + 1u] = num; st->prob_lits[lo + 2u] = den;
  st->n_prob_lits = lo + 3u;
  return dag_mk_node(st->dag, OP_REAL_LIT, AR_LITERAL, lo, 3u, st->real_sort);
}

static u64 cd_pack_limbs(CdclTState * st, u64 neg, const u64 * src, u32 n) {
  if (n > st->cap_limb_scr) {
    u32 nc = st->cap_limb_scr; while (nc < n) { nc = nc * 2u; }
    u64 * nl = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    if (nl == nullptr) { return BI_OOM; }
    st->limb_scr = nl; st->cap_limb_scr = nc;
  }
  for (u32 i = 0u; i < n; i = i + 1u) { st->limb_scr[i] = src[i]; }
  if (!cd_ensure_pool(st, static_cast<u64>(n) + 64ULL)) { return BI_OOM; }
  return bi_pack_limbs(st->bi_pool, neg, st->limb_scr, static_cast<u64>(n));
}

bool cd_lira_decode_lit_br(CdclTState * st, u32 tid, BigRat * out) {
  NodeRec const & nd = st->dag->nodes[tid]; u32 op = node_op(nd);
  if (nd.a0 > st->n_prob_lits || nd.a1 > st->n_prob_lits - nd.a0) { return false; }
  if (op == OP_INT_POS || op == OP_INT_NEG) {
    if (op == OP_INT_NEG && nd.a1 == 0u) { return false; }
    if (nd.a1 == 0u) { *out = st->br_zero; return true; }
    u64 h = cd_pack_limbs(st, (op == OP_INT_NEG) ? 1ULL : 0ULL, st->prob_lits + nd.a0, nd.a1);
    if (h == BI_OOM || (op == OP_INT_NEG && h == BI_ZERO)) { return false; }
    out->num = h; out->den = BI_ONE; return true;
  }
  if (nd.a1 == 0u) { *out = st->br_zero; return true; }
  if (nd.a1 < 3u) { return false; }
  const u64 * ls = st->prob_lits + nd.a0;
  u64 neg = ls[0] & 1ULL, plen = ls[0] >> 1ULL;
  if (plen == 0ULL || plen >= static_cast<u64>(nd.a1) - 1ULL) { return false; }
  u32 pn = static_cast<u32>(plen), qn = nd.a1 - 1u - pn;
  if (ls[pn] == 0ULL || ls[1u + pn + qn - 1u] == 0ULL) { return false; }
  u64 pp = cd_pack_limbs(st, 0ULL, ls + 1u, pn);
  u64 qp = cd_pack_limbs(st, 0ULL, ls + 1u + pn, qn);
  if (pp == BI_OOM || qp == BI_OOM || pp == BI_ZERO || qp == BI_ZERO ||
      !cd_ensure_pool(st, static_cast<u64>(pn + qn) * 4ULL + 128ULL) ||
      bi_gcd(st->bi_pool, pp, qp) != BI_ONE) { return false; }
  u64 nb = (neg != 0ULL) ? bi_neg(st->bi_pool, pp) : pp;
  if (nb == BI_OOM) { return false; }
  out->num = nb; out->den = qp; return true;
}

bool cd_lira_is_small_const(const CdclTState * st, u32 tid) {
  NodeRec const & nd = st->dag->nodes[tid]; u32 op = node_op(nd);
  if (op == OP_INT_POS || op == OP_INT_NEG) {
    if (nd.a1 == 0u) { return op == OP_INT_POS; }
    return nd.a1 == 1u && !(op == OP_INT_NEG && st->prob_lits[nd.a0] == 0ULL) &&
           st->prob_lits[nd.a0] < 0x10000000000000ULL;
  }
  if (op == OP_REAL_LIT) {
    if (nd.a1 == 0u) { return true; }
    if (nd.a1 != 3u) { return false; }
    u64 h = st->prob_lits[nd.a0], m = st->prob_lits[nd.a0 + 1u], d = st->prob_lits[nd.a0 + 2u];
    return (h == 2ULL || h == 3ULL) && m > 0ULL && m < 0x10000000000000ULL &&
           d > 0ULL && d < 0x04000000ULL;
  }
  return false;
}

bool cd_lira_acc_add_term(CdclTState * st, u32 var, const BigRat * coeff) {
  if (coeff->num == BI_ZERO) { return true; }
  for (u32 i = 0u; i < st->acc_len; i = i + 1u) {
    if (st->acc_terms[i].var != var) { continue; }
    if (!cd_lira_br_op(st, &st->br_s[4], &st->acc_terms[i].c, coeff, 0u)) { return false; }
    if (st->br_s[4].num == BI_ZERO) {
      sundance_lira_mark_var_vmap(st->lira_ctx, var);
      u32 last = st->acc_len - 1u;
      if (i != last) {
        st->acc_terms[i].c = st->acc_terms[last].c;
        st->acc_terms[i].var = st->acc_terms[last].var; st->acc_terms[i].pad = 0u;
      }
      st->acc_len = last;
    } else { st->acc_terms[i].c = st->br_s[4]; }
    return true;
  }
  if (st->acc_len >= st->cap_acc_terms) {
    u32 nc = st->cap_acc_terms * 2u;
    CdAffTerm * nt = reinterpret_cast<CdAffTerm *>(
        st->arena.alloc_bytes(static_cast<u64>(nc) * sizeof(CdAffTerm), 8ULL));
    if (nt == nullptr) { return false; }
    for (u32 i = 0u; i < st->acc_len; i = i + 1u) {
      nt[i].c = st->acc_terms[i].c; nt[i].var = st->acc_terms[i].var; nt[i].pad = 0u;
    }
    st->acc_terms = nt; st->cap_acc_terms = nc;
  }
  st->acc_terms[st->acc_len].c = *coeff; st->acc_terms[st->acc_len].var = var;
  st->acc_terms[st->acc_len].pad = 0u; st->acc_len += 1u;
  return true;
}

bool cd_lira_acc_add_aff(CdclTState * st, u32 tid, const BigRat * scale) {
  if (tid >= st->eg->cap_dag_terms || st->aff_ready[tid] == 0u) { return false; }
  CdAffForm const * f = &st->aff[tid];
  if (!cd_lira_br_op(st, &st->br_s[3], &f->c, scale, 2u) ||
      !cd_lira_br_op(st, &st->acc_c, &st->acc_c, &st->br_s[3], 0u)) {
    return false;
  }
  if (scale->num == BI_ZERO) {
    for (u32 i = 0u; i < f->len; i = i + 1u) {
      sundance_lira_mark_var_vmap(st->lira_ctx, st->aff_terms[f->off + i].var);
    }
    return true;
  }
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    if (!cd_lira_br_op(st, &st->br_s[3], &st->aff_terms[f->off + i].c, scale, 2u) ||
        !cd_lira_acc_add_term(st, st->aff_terms[f->off + i].var, &st->br_s[3])) { return false; }
  }
  return true;
}

bool cd_lira_emit_aff(CdclTState * st, u32 tid) {
  u32 need = st->n_aff_terms + st->acc_len;
  if (need > st->cap_aff_terms) {
    u32 nc = st->cap_aff_terms; while (nc < need) { nc = nc * 2u; }
    CdAffTerm * nt = reinterpret_cast<CdAffTerm *>(
        st->arena.alloc_bytes(static_cast<u64>(nc) * sizeof(CdAffTerm), 8ULL));
    if (nt == nullptr) { return false; }
    for (u32 i = 0u; i < st->n_aff_terms; i = i + 1u) {
      nt[i].c = st->aff_terms[i].c; nt[i].var = st->aff_terms[i].var; nt[i].pad = 0u;
    }
    st->aff_terms = nt; st->cap_aff_terms = nc;
  }
  u32 off = st->n_aff_terms;
  for (u32 i = 0u; i < st->acc_len; i = i + 1u) {
    st->aff_terms[off + i].c = st->acc_terms[i].c;
    st->aff_terms[off + i].var = st->acc_terms[i].var; st->aff_terms[off + i].pad = 0u;
  }
  st->n_aff_terms = off + st->acc_len;
  st->aff[tid].c = st->acc_c; st->aff[tid].off = off; st->aff[tid].len = st->acc_len;
  st->aff_ready[tid] = 1u;
  return true;
}

u32 cd_lira_mk_lvar(CdclTState * st, u32 tid, u32 is_int, u32 is_shared) {
  u32 lv = sundance_lira_add_var(st->lira_ctx, is_int, tid, is_shared);
  if (lv == CPC_NONE_ID) { return CPC_NONE_ID; }
  if (lv >= st->cap_lvars) {
    u32 nc = st->cap_lvars * 2u; while (nc <= lv) { nc = nc * 2u; }
    u8 * ni = st->arena.alloc_bytes(nc, 1ULL);
    if (ni == nullptr) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < st->n_lvars; i = i + 1u) { ni[i] = st->lvar_is_int[i]; }
    st->lvar_is_int = ni; st->cap_lvars = nc;
  }
  st->lvar_is_int[lv] = static_cast<u8>(is_int != 0u ? 1u : 0u);
  if (lv >= st->n_lvars) { st->n_lvars = lv + 1u; }
  if (tid < st->eg->cap_dag_terms && st->tid_to_lvar[tid] == CPC_NONE_ID) {
    st->tid_to_lvar[tid] = lv;
  }
  return lv;
}

u32 cd_lira_commit_hyp(CdclTState * st, u32 kind, i32 lit, u32 tid) {
  const DagView * d = st->dag; u32 nt = st->acc_len;
  bool int_ok = (tid == CPC_NONE_ID) ? (nt > 0u)
    : (tid < d->n_nodes && d->nodes[d->nodes[tid].a0].sort_id == st->int_sort);
  if (kind == 1u && st->acc_c.den == BI_ONE && int_ok) {
    bool all_int = true;
    for (u32 i = 0u; i < nt; i = i + 1u) {
      u32 v = st->acc_terms[i].var;
      if (v >= st->cap_lvars || st->lvar_is_int[v] == 0u || st->acc_terms[i].c.den != BI_ONE) {
        all_int = false; break;
      }
    }
    if (all_int) {
      if (!cd_lira_br_op(st, &st->acc_c, &st->acc_c, &st->br_one, 0u)) { return CPC_NONE_ID; }
      kind = 0u;
    }
  }
  if (nt > st->cap_hyp_scr) {
    u32 nc = st->cap_hyp_scr; while (nc < nt) { nc = nc * 2u; }
    u32 * nv = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 4ULL, 4ULL));
    u64 * nb = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    i64 * ni = reinterpret_cast<i64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    if (nv == nullptr || nb == nullptr || ni == nullptr) { return CPC_NONE_ID; }
    st->hyp_v_scr = nv; st->hyp_b_scr = nb; st->hyp_i_scr = ni; st->cap_hyp_scr = nc;
  }
  bool all_den1 = (st->acc_c.den == BI_ONE) && ((st->acc_c.num & 1ULL) != 0ULL);
  for (u32 i = 0u; i < nt && all_den1; i = i + 1u) {
    if (st->acc_terms[i].c.den != BI_ONE || (st->acc_terms[i].c.num & 1ULL) == 0ULL) {
      all_den1 = false;
    }
  }
  if (all_den1 && nt <= 256u) {
    auto unbox_i64 = [](u64 h) -> i64 {
      return static_cast<i64>((h >> 1ULL) | (h & BI_SIGN_BIT));
    };
    i64 c0_i = unbox_i64(st->acc_c.num);
    for (u32 i = 0u; i < nt; i = i + 1u) {
      st->hyp_v_scr[i] = st->acc_terms[i].var;
      st->hyp_i_scr[i] = unbox_i64(st->acc_terms[i].c.num);
    }
    u32 hid = sundance_lira_add_hyp_i64(st->lira_ctx, kind, c0_i, st->hyp_v_scr, st->hyp_i_scr, nt);
    if (hid == CPC_NONE_ID) { return CPC_NONE_ID; }
    sundance_lira_set_hyp_meta(st->lira_ctx, hid, lit, tid);
    return hid;
  }
  if (!cd_ensure_pool(st, static_cast<u64>(nt) * 32ULL + 1024ULL)) { return CPC_NONE_ID; }
  u64 lcm_bi = st->acc_c.den;
  for (u32 i = 0u; i < nt; i = i + 1u) {
    u64 dn = st->acc_terms[i].c.den;
    if (dn == BI_ONE) { continue; }
    u64 g = bi_gcd(st->bi_pool, lcm_bi, dn);
    u64 q = (g == BI_OOM) ? BI_OOM : bi_divmod(st->bi_pool, dn, g, nullptr);
    lcm_bi = (q == BI_OOM) ? BI_OOM : bi_mul(st->bi_pool, lcm_bi, q);
    if (lcm_bi == BI_OOM) { return CPC_NONE_ID; }
  }
  u64 mc = bi_divmod(st->bi_pool, lcm_bi, st->acc_c.den, nullptr);
  u64 c0_bi = (mc == BI_OOM) ? BI_OOM : bi_mul(st->bi_pool, st->acc_c.num, mc);
  if (c0_bi == BI_OOM) { return CPC_NONE_ID; }
  for (u32 i = 0u; i < nt; i = i + 1u) {
    u64 m = bi_divmod(st->bi_pool, lcm_bi, st->acc_terms[i].c.den, nullptr);
    u64 cb = (m == BI_OOM) ? BI_OOM : bi_mul(st->bi_pool, st->acc_terms[i].c.num, m);
    if (cb == BI_OOM) { return CPC_NONE_ID; }
    st->hyp_v_scr[i] = st->acc_terms[i].var; st->hyp_b_scr[i] = cb;
  }
  u32 hid = sundance_lira_add_hyp_bignum(st->lira_ctx, kind, c0_bi,
                                         st->hyp_v_scr, st->hyp_b_scr, nt);
  if (hid == CPC_NONE_ID) { return CPC_NONE_ID; }
  sundance_lira_set_hyp_meta(st->lira_ctx, hid, lit, tid);
  return hid;
}

bool cdclt_cpcp_emit_refl_cc(CdclTState * st, u32 u_tid, u32 eq_tid, i32 pos_lit) {
  if (st->cpcp_mode == 0u) { cdclt_queue_ext_unit(st, pos_lit); return true; }
  if (eq_tid < st->eg->cap_dag_terms && (st->step_concl_done[eq_tid] & 1u) != 0u) {
    if ((st->step_concl_done[eq_tid] & 2u) == 0u) {
      cdclt_queue_ext_unit(st, pos_lit); st->step_concl_done[eq_tid] |= 2u;
    }
    return true;
  }
  u32 cc_off = (st->n_aux_bytes + 7u) & (~7u), cc_len = 40u, map_off = cc_off + 40u;
  u32 end_off = (map_off + 4u + 7u) & (~7u);
  if (!cdclt_ensure_aux(st, end_off)) { st->cpcp_failed = 1u; return false; }
  for (u32 z = st->n_aux_bytes; z < end_off; z = z + 1u) { st->aux_bytes[z] = 0u; }
  cdclt_wr_u32_le(st->aux_bytes, cc_off + 0ULL, 0x31304343u);
  cdclt_wr_u32_le(st->aux_bytes, cc_off + 4ULL, 1u);
  cdclt_wr_u32_le(st->aux_bytes, cc_off + 28ULL, u_tid);
  cdclt_wr_u32_le(st->aux_bytes, map_off, u_tid);
  st->n_aux_bytes = end_off; st->last_non_cc_aux = end_off;
  st->u32_scr[0] = cc_off; st->u32_scr[1] = cc_len; st->u32_scr[2] = map_off; st->u32_scr[3] = 1u;
  cdclt_emit_step(st, STEP_SUB_CC, eq_tid, st->u32_scr, 4u);
  st->i32_scr[0] = pos_lit;
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u)) { return false; }
  cdclt_queue_ext_unit(st, pos_lit);
  if (eq_tid < st->eg->cap_dag_terms) { st->step_concl_done[eq_tid] |= 3u; }
  return st->cpcp_failed == 0u;
}

static u32 cd_collect_lfk_vmap(CdclTState * st, u32 root, u32 * vmap, u32 nv) {
  const DagView * d = st->dag;
  u32 * stk = reinterpret_cast<u32 *>(st->limb_scr) + 64u;
  stk[0] = root; u32 sp = 1u, steps = 0u;
  while (sp > 0u && steps < 4096u) {
    sp = sp - 1u; steps += 1u; u32 u = stk[sp];
    NodeRec const & nd = d->nodes[u]; u32 op = node_op(nd), ar = node_ar(nd);
    if (op == OP_INT_POS || op == OP_INT_NEG || op == OP_REAL_LIT) {
      if (!cd_lira_is_small_const(st, u)) { return CPC_NONE_ID; }
      continue;
    }
    if (op == 0x0022u || op == 0x0035u || op == 0x0023u || op == 0x0036u ||
        op == 0x0020u || op == 0x0033u || op == 0x0030u) {
      u32 nc = (ar == AR_INLINE1) ? 1u : ((ar == AR_INLINE2) ? 2u : nd.a1);
      if (sp + nc > 128u) { return CPC_NONE_ID; }
      for (u32 k = 0u; k < nc; k = k + 1u) {
        stk[sp] = (ar == AR_INLINE1) ? nd.a0
                : ((ar == AR_INLINE2) ? ((k == 0u) ? nd.a0 : nd.a1) : d->pool[nd.a0 + k]);
        sp += 1u;
      }
      continue;
    }
    if ((op == 0x0024u || op == 0x0037u) && ar == AR_INLINE2) {
      bool s0 = cd_lira_is_small_const(st, nd.a0), s1 = cd_lira_is_small_const(st, nd.a1);
      if (!s0 && !s1) { return CPC_NONE_ID; }
      if (sp + 2u > 128u) { return CPC_NONE_ID; }
      if (!s0) { stk[sp] = nd.a0; sp += 1u; }
      if (!s1) { stk[sp] = nd.a1; sp += 1u; }
      continue;
    }
    if (op == 0x0038u || op == OP_PURIFY) { return CPC_NONE_ID; }
    bool found = false;
    for (u32 i = 0u; i < nv; i = i + 1u) { if (vmap[i] == u) { found = true; break; } }
    if (!found) { if (nv >= 60u) { return CPC_NONE_ID; } vmap[nv] = u; nv += 1u; }
  }
  return (sp == 0u) ? nv : CPC_NONE_ID;
}

bool cd_lira_emit_const_lfk(CdclTState * st, u32 tid, i32 ulit, bool ok) {
  if (st->cpcp_mode == 0u || !cdclt_ensure_dag(st, 4u, 4u)) { return false; }
  NodeRec const & nd = st->dag->nodes[tid]; u32 op = node_op(nd);
  if (node_ar(nd) != AR_INLINE2) { return false; }
  bool is_eq = (op == OP_EQ);
  if (is_eq && ok) { return false; }
  bool is_strict = (op == 0x002Au || op == 0x002Cu || op == 0x003Bu || op == 0x003Du);
  u32 asort = (st->dag->nodes[nd.a0].sort_id == st->real_sort) ? 1u : 0u;
  u32 * vmap = reinterpret_cast<u32 *>(st->limb_scr); u32 nv = 0u;
  if (nd.a0 == nd.a1) { vmap[0] = nd.a0; nv = 1u; }
  else {
    nv = cd_collect_lfk_vmap(st, nd.a0, vmap, 0u);
    if (nv != CPC_NONE_ID) { nv = cd_collect_lfk_vmap(st, nd.a1, vmap, nv); }
  }
  if (nv == CPC_NONE_ID) { return false; }
  u32 concl = ok ? tid : cdclt_mk_not(st->dag, tid);
  u32 aoff = (st->n_aux_bytes + 7u) & (~7u);
  if (concl == CPC_NONE_ID || !cdclt_ensure_aux(st, aoff + 512u)) { return false; }
  for (u32 z = st->n_aux_bytes; z < aoff; z = z + 1u) { st->aux_bytes[z] = 0u; }
  u32 fl = asort | (is_eq ? 2u : 0u) | (is_strict ? 4u : 0u) | (ok ? 8u : 0u) | (nv << 8u);
  u32 w = sundance_lira_emit_const_lfk(st->lira_ctx,
                                       static_cast<u64>(aoff) | (static_cast<u64>(fl) << 32ULL),
                                       &st->acc_c, vmap, st->aux_bytes + aoff, st->u32_scr);
  if (w == 0u) { return false; }
  st->n_aux_bytes = aoff + w; st->last_non_cc_aux = aoff + w;
  cdclt_emit_step(st, STEP_SUB_LFK, concl, st->u32_scr, 4u);
  st->i32_scr[0] = ulit;
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u)) { return false; }
  cdclt_queue_ext_unit(st, ulit);
  return st->cpcp_failed == 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_lira_lin "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

bool cd_lira_br_op(CdclTState * st, BigRat * out, const BigRat * a, const BigRat * b, u32 op);
u32  cdclt_mk_int_u64(CdclTState * st, u64 mag, bool neg);
u32  cdclt_mk_real_small(CdclTState * st, bool neg, u64 num, u64 den);
bool cd_lira_decode_lit_br(CdclTState * st, u32 tid, BigRat * out);
bool cd_lira_is_small_const(const CdclTState * st, u32 tid);
bool cd_lira_acc_add_term(CdclTState * st, u32 var, const BigRat * coeff);
bool cd_lira_acc_add_aff(CdclTState * st, u32 tid, const BigRat * scale);
bool cd_lira_emit_aff(CdclTState * st, u32 tid);
u32  cd_lira_mk_lvar(CdclTState * st, u32 tid, u32 is_int, u32 is_shared);
u32  cd_lira_commit_hyp(CdclTState * st, u32 kind, i32 lit, u32 tid);
bool cd_lira_emit_const_lfk(CdclTState * st, u32 tid, i32 ulit, bool ok);

static inline void cd_acc_reset(CdclTState * st) { st->acc_len = 0u; st->acc_c = st->br_zero; }

static inline bool cd_emit_var_aff(CdclTState * st, u32 tid, u32 lv) {
  cd_acc_reset(st);
  return cd_lira_acc_add_term(st, lv, &st->br_one) && cd_lira_emit_aff(st, tid);
}
static bool cd_purify_nl_term(CdclTState * st, u32 tid, u32 is_int) {
  if (st->raw_wit_mode == 0u || eg_import_dag_term(st->eg, st->dag, tid) == CPC_NONE_ID)
    return false;
  pf_sync_from_egraph(st->pf, st->eg); st->has_nl_purified = 1u;
  u32 lv = cd_lira_mk_lvar(st, tid, is_int, 1u);
  return lv != CPC_NONE_ID && cd_emit_var_aff(st, tid, lv);
}

static i32 cd_mk_cmp_var(CdclTState * st, u32 tid, u32 lhs, u32 rhs, bool strict) {
  if (st->aff_ready[lhs] == 0u || st->aff_ready[rhs] == 0u) { return 0; }
  cd_acc_reset(st);
  if (!cd_lira_acc_add_aff(st, lhs, &st->br_one) || !cd_lira_acc_add_aff(st, rhs, &st->br_neg1))
    return 0;
  if (st->acc_len == 0u) {
    bool neg = (bi_is_neg(st->bi_pool, st->acc_c.num) != 0ULL);
    bool ok = strict ? neg : (neg || st->acc_c.num == BI_ZERO);
    i32 v = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, tid);
    if (v <= 0) { return 0; }
    i32 ul = ok ? v : -v;
    if (!cd_lira_emit_const_lfk(st, tid, ul, ok)) { cdclt_queue_ext_unit(st, ul); }
    return v;
  }
  u32 hp = cd_lira_commit_hyp(st, strict ? 1u : 0u, 0, tid);
  cd_acc_reset(st);
  if (!cd_lira_acc_add_aff(st, rhs, &st->br_one) || !cd_lira_acc_add_aff(st, lhs, &st->br_neg1))
    return 0;
  u32 hn = cd_lira_commit_hyp(st, strict ? 0u : 1u, 0, tid);
  if (hp == CPC_NONE_ID || hn == CPC_NONE_ID) { return 0; }
  i32 v = cdclt_new_var(st, ATOM_ARITH, hp, hn, tid);
  if (v <= 0) { return 0; }
  st->var_pos_hyp[static_cast<u32>(v)] = hp; st->var_neg_hyp[static_cast<u32>(v)] = hn;
  sundance_lira_set_hyp_meta(st->lira_ctx, hp, v, tid);
  sundance_lira_set_hyp_meta(st->lira_ctx, hn, -v, tid);
  return v;
}

static u32 cd_get_to_int_lvar(CdclTState * st, u32 r_tid) {
  if (st->to_int_lvar[r_tid] != CPC_NONE_ID) { return st->to_int_lvar[r_tid]; }
  if (st->aff_ready[r_tid] == 0u || st->int_sort == CPC_NONE_ID || st->real_sort == CPC_NONE_ID ||
      !cdclt_ensure_dag(st, 12u, 12u) || !cdclt_ensure_vars(st, 4u)) { return CPC_NONE_ID; }
  DagView * d = st->dag;
  u32 ti_t = dag_mk_node(d, 0x0031u, AR_INLINE1, r_tid, 0u, st->int_sort);
  u32 tr_t = (ti_t != CPC_NONE_ID) ? dag_mk_node(d, 0x0030u, AR_INLINE1, ti_t, 0u, st->real_sort)
                                   : CPC_NONE_ID;
  u32 one_t = cdclt_mk_real_small(st, false, 1ULL, 1ULL);
  u32 sm_t = (tr_t != CPC_NONE_ID && one_t != CPC_NONE_ID)
               ? dag_mk_node(d, 0x0035u, AR_INLINE2, tr_t, one_t, st->real_sort) : CPC_NONE_ID;
  u32 lo_t = (sm_t != CPC_NONE_ID)
               ? dag_mk_node(d, 0x003Au, AR_INLINE2, tr_t, r_tid, d->bool_sort) : CPC_NONE_ID;
  u32 hi_t = (lo_t != CPC_NONE_ID)
               ? dag_mk_node(d, 0x003Bu, AR_INLINE2, r_tid, sm_t, d->bool_sort) : CPC_NONE_ID;
  if (hi_t == CPC_NONE_ID) { return CPC_NONE_ID; }
  u32 k = cd_lira_mk_lvar(st, ti_t, 1u, 1u);
  if (k == CPC_NONE_ID || !cd_emit_var_aff(st, ti_t, k) || !cd_emit_var_aff(st, tr_t, k)) {
    return CPC_NONE_ID;
  }
  st->to_int_lvar[r_tid] = k;
  cd_acc_reset(st);
  if (!cd_lira_acc_add_term(st, k, &st->br_one) || !cd_lira_acc_add_aff(st, r_tid, &st->br_neg1))
    return CPC_NONE_ID;
  u32 h_lo = cd_lira_commit_hyp(st, 0u, 0, lo_t);
  cd_acc_reset(st); st->acc_c = st->br_neg1;
  if (!cd_lira_acc_add_aff(st, r_tid, &st->br_one) || !cd_lira_acc_add_term(st, k, &st->br_neg1))
    return CPC_NONE_ID;
  u32 h_hi = cd_lira_commit_hyp(st, 1u, 0, hi_t);
  i32 vlo = (h_lo != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_ARITH, h_lo, CPC_NONE_ID, lo_t) : 0;
  i32 vhi = (h_hi != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_ARITH, h_hi, CPC_NONE_ID, hi_t) : 0;
  if (vlo <= 0 || vhi <= 0) { return CPC_NONE_ID; }
  st->var_pos_hyp[static_cast<u32>(vlo)] = h_lo; st->var_pos_hyp[static_cast<u32>(vhi)] = h_hi;
  sundance_lira_set_hyp_meta(st->lira_ctx, h_lo, vlo, lo_t);
  sundance_lira_set_hyp_meta(st->lira_ctx, h_hi, vhi, hi_t);
  cdclt_queue_ext_unit(st, vlo); cdclt_queue_ext_unit(st, vhi);
  return k;
}

bool cdclt_linearize_one(CdclTState * st, u32 tid) {
  if (st->aff_ready[tid] != 0u) { return true; }
  if (!cdclt_ensure_dag(st, 16u, 16u)) { return false; }
  DagView * d = st->dag;
  u32 a0 = d->nodes[tid].a0, a1 = d->nodes[tid].a1, oa = d->nodes[tid].op_ar;
  u32 sid = d->nodes[tid].sort_id, op = oa & 0xFFFFu, ar = oa >> 16u;
  u32 is_int = (sid == st->int_sort) ? 1u : 0u;
  if (op == OP_INT_POS || op == OP_INT_NEG || op == OP_REAL_LIT) {
    if (!cd_lira_decode_lit_br(st, tid, &st->br_s[0])) { return false; }
    if (!cd_lira_is_small_const(st, tid)) {
      u32 lv = cd_lira_mk_lvar(st, tid, is_int, 2u);
      if (lv == CPC_NONE_ID || !cd_emit_var_aff(st, tid, lv) ||
          !cd_lira_br_op(st, &st->br_s[1], &st->br_zero, &st->br_s[0], 1u)) { return false; }
      cd_acc_reset(st); st->acc_c = st->br_s[1];
      if (!cd_lira_acc_add_term(st, lv, &st->br_one)) { return false; }
      u32 hd = cd_lira_commit_hyp(st, 2u, 0, CPC_NONE_ID);
      return hd != CPC_NONE_ID && sundance_lira_assert_hyp(st->lira_ctx, hd) != 0u;
    }
    cd_acc_reset(st); st->acc_c = st->br_s[0]; return cd_lira_emit_aff(st, tid);
  }
  if (op == OP_SYM_REF) {
    if (a0 >= d->n_syms || sym_kind(d->syms[a0]) != SYM_FUN) { return false; }
    u32 lv = st->sym_to_lvar[a0];
    if (lv == CPC_NONE_ID) {
      lv = cd_lira_mk_lvar(st, tid, is_int, 1u);
      if (lv == CPC_NONE_ID) { return false; }
      st->sym_to_lvar[a0] = lv;
    }
    return cd_emit_var_aff(st, tid, lv);
  }
  if (op == OP_SYM_APP || op == OP_ARRAY_SELECT || op == OP_ARRAY_DEQ_DIFF || op == OP_ITE) {
    if (eg_import_dag_term(st->eg, d, tid) == CPC_NONE_ID) { return false; }
    pf_sync_from_egraph(st->pf, st->eg);
    if (op == OP_ARRAY_SELECT && st->at != nullptr) {
      arr_import_dag(st->at, st->eg); pf_sync_from_egraph(st->pf, st->eg);
    }
    u32 lv = cd_lira_mk_lvar(st, tid, is_int, 1u);
    return lv != CPC_NONE_ID && cd_emit_var_aff(st, tid, lv);
  }
  if (op == OP_PURIFY || op == 0x0030u) {
    cd_acc_reset(st);
    return st->aff_ready[a0] != 0u && cd_lira_acc_add_aff(st, a0, &st->br_one) &&
           cd_lira_emit_aff(st, tid);
  }
  if (op == 0x0031u) {
    u32 k = cd_get_to_int_lvar(st, a0);
    return k != CPC_NONE_ID && cd_emit_var_aff(st, tid, k);
  }
  if (op == 0x0020u || op == 0x0033u) {
    cd_acc_reset(st);
    return st->aff_ready[a0] != 0u && cd_lira_acc_add_aff(st, a0, &st->br_neg1) &&
           cd_lira_emit_aff(st, tid);
  }
  if (op == 0x0021u || op == 0x0034u) {
    if (st->aff_ready[a0] == 0u || !cdclt_ensure_vars(st, 4u)) { return false; }
    u32 zt = is_int ? cdclt_mk_int_u64(st, 0ULL, false)
                    : cdclt_mk_real_small(st, false, 0ULL, 1ULL);
    u32 ng_t = (zt != CPC_NONE_ID)
                 ? dag_mk_node(d, is_int ? 0x0020u : 0x0033u, AR_INLINE1, a0, 0u, sid)
                 : CPC_NONE_ID;
    u32 ge_t = (ng_t != CPC_NONE_ID)
                 ? dag_mk_node(d, is_int ? 0x0029u : 0x003Au, AR_INLINE2, zt, a0, d->bool_sort)
                 : CPC_NONE_ID;
    if (ge_t == CPC_NONE_ID) { return false; }
    if (st->aff_ready[zt] == 0u) { cd_acc_reset(st); if (!cd_lira_emit_aff(st, zt)) return false; }
    if (st->aff_ready[ng_t] == 0u) {
      cd_acc_reset(st);
      if (!cd_lira_acc_add_aff(st, a0, &st->br_neg1) || !cd_lira_emit_aff(st, ng_t)) return false;
    }
    i32 vge = cd_mk_cmp_var(st, ge_t, zt, a0, false);
    u32 eu = eg_import_dag_term(st->eg, d, tid), ec0 = eg_import_dag_term(st->eg, d, a0);
    u32 eng = eg_import_dag_term(st->eg, d, ng_t);
    pf_sync_from_egraph(st->pf, st->eg);
    u32 lv = cd_lira_mk_lvar(st, tid, is_int, 1u);
    if (vge <= 0 || eu == CPC_NONE_ID || ec0 == CPC_NONE_ID || eng == CPC_NONE_ID ||
        lv == CPC_NONE_ID || !cd_emit_var_aff(st, tid, lv)) { return false; }
    i32 eq1 = cdclt_mk_eq_lit_eids(st, eu, ec0), eq2 = cdclt_mk_eq_lit_eids(st, eu, eng);
    if (eq1 <= 0 || eq2 <= 0) { return false; }
    st->i32_scr[0] = -vge; st->i32_scr[1] = eq1; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    st->i32_scr[0] = vge;  st->i32_scr[1] = eq2; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    return true;
  }
  if (op == 0x0024u || op == 0x0037u) {
    u32 nc = (ar == AR_INLINE2) ? 2u : a1;
    u32 c0 = (ar == AR_INLINE2) ? a0 : d->pool[a0];
    if (st->aff_ready[c0] == 0u) { return false; }
    u32 c0_op = node_op(d->nodes[c0]);
    bool c0_lit = (c0_op == OP_INT_POS || c0_op == OP_INT_NEG || c0_op == OP_REAL_LIT);
    bool used_big = false, acc_const = false;
    cd_acc_reset(st);
    if (st->aff[c0].len == 0u) {
      st->acc_c = st->aff[c0].c; acc_const = true;
    } else if (c0_lit && cd_lira_decode_lit_br(st, c0, &st->br_s[1])) {
      st->acc_c = st->br_s[1]; acc_const = true; used_big = true;
    } else if (!cd_lira_acc_add_aff(st, c0, &st->br_one)) { return false; }
    for (u32 i = 1u; i < nc; i = i + 1u) {
      u32 ch = (ar == AR_INLINE2) ? a1 : d->pool[a0 + i];
      if (st->aff_ready[ch] == 0u) { return false; }
      u32 ch_op = node_op(d->nodes[ch]);
      bool ch_lit = (ch_op == OP_INT_POS || ch_op == OP_INT_NEG || ch_op == OP_REAL_LIT);
      bool has_k = false;
      if (st->aff[ch].len == 0u) { st->br_s[1] = st->aff[ch].c; has_k = true; }
      else if (ch_lit && cd_lira_decode_lit_br(st, ch, &st->br_s[1])) {
        has_k = true; used_big = true;
      }
      if (has_k) {
        if (!cd_lira_br_op(st, &st->acc_c, &st->acc_c, &st->br_s[1], 2u)) { return false; }
        if (st->br_s[1].num == BI_ZERO) {
          for (u32 j = 0u; j < st->acc_len; j = j + 1u) {
            sundance_lira_mark_var_vmap(st->lira_ctx, st->acc_terms[j].var);
          }
          st->acc_len = 0u; acc_const = true;
        } else {
          for (u32 j = 0u; j < st->acc_len; j = j + 1u) {
            if (!cd_lira_br_op(st, &st->acc_terms[j].c, &st->acc_terms[j].c, &st->br_s[1], 2u)) {
              return false;
            }
          }
        }
      } else if (acc_const || st->acc_len == 0u) {
        st->br_s[1] = st->acc_c; cd_acc_reset(st);
        if (!cd_lira_acc_add_aff(st, ch, &st->br_s[1])) { return false; }
        acc_const = (st->br_s[1].num == BI_ZERO);
      } else { return cd_purify_nl_term(st, tid, is_int); }
    }
    if (used_big && st->cpcp_mode != 0u) {
      u32 lv = cd_lira_mk_lvar(st, tid, is_int, 2u);
      if (lv == CPC_NONE_ID || !cd_lira_acc_add_term(st, lv, &st->br_neg1)) { return false; }
      u32 hd = cd_lira_commit_hyp(st, 2u, 0, CPC_NONE_ID);
      if (hd == CPC_NONE_ID || sundance_lira_assert_hyp(st->lira_ctx, hd) == 0u) { return false; }
      return cd_emit_var_aff(st, tid, lv);
    }
    return cd_lira_emit_aff(st, tid);
  }
  if (op == 0x0038u) {
    if (ar != AR_INLINE2 || st->aff_ready[a0] == 0u || st->aff_ready[a1] == 0u) { return false; }
    if (st->aff[a1].len != 0u || st->aff[a1].c.num == BI_ZERO) {
      return cd_purify_nl_term(st, tid, 0u);
    }
    cd_acc_reset(st);
    return cd_lira_br_op(st, &st->br_s[1], &st->br_one, &st->aff[a1].c, 3u) &&
           cd_lira_acc_add_aff(st, a0, &st->br_s[1]) && cd_lira_emit_aff(st, tid);
  }
  if (op == 0x0025u || op == 0x0026u) {
    if (ar != AR_INLINE2 || st->aff_ready[a0] == 0u || st->aff_ready[a1] == 0u) { return false; }
    if (st->aff[a1].len != 0u || st->aff[a1].c.num == BI_ZERO || st->aff[a1].c.den != BI_ONE) {
      return cd_purify_nl_term(st, tid, 1u);
    }
    st->br_s[1] = st->aff[a1].c; BigRat dv = st->br_s[1];
    if ((dv.num & 1ULL) == 0ULL) { return false; }
    i64 d_val = static_cast<i64>((dv.num >> 1ULL) | (dv.num & BI_SIGN_BIT));
    bool d_neg = (d_val < 0);
    u64 d_mag = d_neg ? (0ULL - static_cast<u64>(d_val)) : static_cast<u64>(d_val);
    if (d_mag == 0ULL || d_mag >= 0x10000000000000ULL) { return false; }
    for (u32 i = 0u; i < st->n_divs; i = i + 1u) {
      if (st->divs[i].num_tid == a0 && br_cmp(st->bi_pool, &st->divs[i].d, &st->br_s[1]) == 0) {
        return cd_emit_var_aff(st, tid, (op == 0x0025u) ? st->divs[i].q_var : st->divs[i].r_var);
      }
    }
    if (st->n_divs >= st->cap_divs) {
      u32 nc = (st->cap_divs < 16u) ? 16u : (st->cap_divs * 2u);
      CdDivCache * ndc = reinterpret_cast<CdDivCache *>(
          st->arena.alloc_bytes(static_cast<u64>(nc) * sizeof(CdDivCache), 8ULL));
      if (ndc == nullptr) { return false; }
      for (u32 i = 0u; i < st->n_divs; i = i + 1u) {
        ndc[i].num_tid = st->divs[i].num_tid; ndc[i].q_var = st->divs[i].q_var;
        ndc[i].r_var = st->divs[i].r_var; ndc[i].pad = 0u; ndc[i].d = st->divs[i].d;
      }
      st->divs = ndc; st->cap_divs = nc;
    }
    bool is_div = (op == 0x0025u);
    u32 q_tid = is_div ? tid : dag_mk_node(d, 0x0025u, AR_INLINE2, a0, a1, st->int_sort);
    u32 r_tid = is_div ? dag_mk_node(d, 0x0026u, AR_INLINE2, a0, a1, st->int_sort) : tid;
    u32 zt = cdclt_mk_int_u64(st, 0ULL, false), dt = cdclt_mk_int_u64(st, d_mag, d_neg);
    u32 ht = cdclt_mk_int_u64(st, d_mag - 1ULL, false);
    if (q_tid == CPC_NONE_ID || r_tid == CPC_NONE_ID || zt == CPC_NONE_ID ||
        dt == CPC_NONE_ID || ht == CPC_NONE_ID || !cdclt_ensure_vars(st, 4u)) { return false; }
    u32 mt = dag_mk_node(d, 0x0024u, AR_INLINE2, dt, q_tid, st->int_sort);
    u32 st_t = (mt != CPC_NONE_ID) ? dag_mk_node(d, 0x0022u, AR_INLINE2, mt, r_tid, st->int_sort)
                                   : CPC_NONE_ID;
    u32 eqt = (st_t != CPC_NONE_ID) ? dag_mk_node(d, OP_EQ, AR_INLINE2, a0, st_t, d->bool_sort)
                                    : CPC_NONE_ID;
    u32 lot = (eqt != CPC_NONE_ID) ? dag_mk_node(d, 0x0029u, AR_INLINE2, zt, r_tid, d->bool_sort)
                                   : CPC_NONE_ID;
    u32 hit = (lot != CPC_NONE_ID) ? dag_mk_node(d, 0x0029u, AR_INLINE2, r_tid, ht, d->bool_sort)
                                   : CPC_NONE_ID;
    if (hit == CPC_NONE_ID) { return false; }
    u32 qv = cd_lira_mk_lvar(st, q_tid, 1u, 0u), rv = cd_lira_mk_lvar(st, r_tid, 1u, 0u);
    st->br_s[1] = dv;
    if (qv == CPC_NONE_ID || rv == CPC_NONE_ID ||
        !cd_lira_br_op(st, &st->br_s[2], &st->br_zero, &st->br_s[1], 1u)) {
      return false;
    }
    cd_acc_reset(st);
    if (!cd_lira_acc_add_aff(st, a0, &st->br_one) || !cd_lira_acc_add_term(st, qv, &st->br_s[2]) ||
        !cd_lira_acc_add_term(st, rv, &st->br_neg1)) { return false; }
    u32 heq = cd_lira_commit_hyp(st, 2u, 0, eqt);
    cd_acc_reset(st);
    if (!cd_lira_acc_add_term(st, rv, &st->br_neg1)) { return false; }
    u32 hlo = cd_lira_commit_hyp(st, 0u, 0, lot);
    cd_acc_reset(st);
    st->acc_c.num = bi_from_i64(st->bi_pool, -static_cast<i64>(d_mag - 1ULL));
    st->acc_c.den = BI_ONE;
    if (st->acc_c.num == BI_OOM || !cd_lira_acc_add_term(st, rv, &st->br_one)) { return false; }
    u32 hhi = cd_lira_commit_hyp(st, 0u, 0, hit);
    i32 ve = (heq != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_ARITH, heq, CPC_NONE_ID, eqt) : 0;
    i32 vl = (hlo != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_ARITH, hlo, CPC_NONE_ID, lot) : 0;
    i32 vh = (hhi != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_ARITH, hhi, CPC_NONE_ID, hit) : 0;
    if (ve <= 0 || vl <= 0 || vh <= 0) { return false; }
    st->var_pos_hyp[static_cast<u32>(ve)] = heq;
    st->var_pos_hyp[static_cast<u32>(vl)] = hlo;
    st->var_pos_hyp[static_cast<u32>(vh)] = hhi;
    sundance_lira_set_hyp_meta(st->lira_ctx, heq, ve, eqt);
    sundance_lira_set_hyp_meta(st->lira_ctx, hlo, vl, lot);
    sundance_lira_set_hyp_meta(st->lira_ctx, hhi, vh, hit);
    cdclt_queue_ext_unit(st, ve); cdclt_queue_ext_unit(st, vl); cdclt_queue_ext_unit(st, vh);
    u32 di = st->n_divs; st->divs[di].num_tid = a0; st->divs[di].q_var = qv;
    st->divs[di].r_var = rv; st->divs[di].d = dv; st->n_divs = di + 1u;
    return cd_emit_var_aff(st, tid, is_div ? qv : rv);
  }
  if (op == 0x0022u || op == 0x0035u || op == 0x0023u || op == 0x0036u) {
    bool is_sub = (op == 0x0023u || op == 0x0036u);
    u32 nc = (ar == AR_INLINE1) ? 1u : ((ar == AR_INLINE2) ? 2u : a1);
    cd_acc_reset(st);
    if (is_sub && nc == 1u) {
      u32 c0 = (ar == AR_POOLED) ? d->pool[a0] : a0;
      return st->aff_ready[c0] != 0u && cd_lira_acc_add_aff(st, c0, &st->br_neg1) &&
             cd_lira_emit_aff(st, tid);
    }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      u32 ch = (ar == AR_INLINE2) ? ((i == 0u) ? a0 : a1) : d->pool[a0 + i];
      if (st->aff_ready[ch] == 0u ||
          !cd_lira_acc_add_aff(st, ch, (is_sub && i > 0u) ? &st->br_neg1 : &st->br_one)) {
        return false;
      }
    }
    return cd_lira_emit_aff(st, tid);
  }
  return false;
}

static bool cd_ensure_lin_stk(CdclTState * st, u32 need) {
  if (need <= st->cap_lin_stk) { return true; }
  u32 nc = (st->cap_lin_stk < 1024u) ? 1024u : st->cap_lin_stk;
  while (nc < need && nc < 0x20000000u) { nc = nc * 2u; }
  if (nc < need) { return false; }
  u32 * ns = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 4ULL, 4ULL));
  if (ns == nullptr) { return false; }
  for (u32 i = 0u; i < st->cap_lin_stk; i = i + 1u) { ns[i] = st->lin_stk[i]; }
  st->lin_stk = ns; st->cap_lin_stk = nc;
  return true;
}

bool cd_ensure_aff_subdag(CdclTState * st, u32 root) {
  if (root >= st->dag->n_nodes) { return false; }
  if (st->aff_ready[root] != 0u) { return true; }
  st->lin_stk[0] = root << 1u; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 item = st->lin_stk[sp], u = item >> 1u;
    if (st->aff_ready[u] != 0u) { continue; }
    NodeRec const & nd = st->dag->nodes[u]; u32 op = node_op(nd), ar = node_ar(nd);
    if ((item & 1u) == 0u) {
      u32 add = (ar == AR_POOLED) ? nd.a1 : 2u;
      if (!cd_ensure_lin_stk(st, sp + add + 2u)) { return false; }
      st->lin_stk[sp] = (u << 1u) | 1u; sp += 1u;
      if (op == OP_SYM_APP || op == OP_ARRAY_SELECT || op == OP_ARRAY_DEQ_DIFF ||
          op == OP_ITE || ar == AR_LITERAL || ar == AR_SYM_REF) { continue; }
      if (ar == AR_INLINE1 && cdclt_is_arith_sort(st, st->dag->nodes[nd.a0].sort_id) &&
          st->aff_ready[nd.a0] == 0u) {
        st->lin_stk[sp] = nd.a0 << 1u; sp += 1u;
      } else if (ar == AR_INLINE2) {
        if (cdclt_is_arith_sort(st, st->dag->nodes[nd.a1].sort_id) && st->aff_ready[nd.a1] == 0u) {
          st->lin_stk[sp] = nd.a1 << 1u; sp += 1u;
        }
        if (cdclt_is_arith_sort(st, st->dag->nodes[nd.a0].sort_id) && st->aff_ready[nd.a0] == 0u) {
          st->lin_stk[sp] = nd.a0 << 1u; sp += 1u;
        }
      } else if (ar == AR_POOLED) {
        for (u32 k = nd.a1; k > 0u; k = k - 1u) {
          u32 ch = st->dag->pool[nd.a0 + k - 1u];
          if (cdclt_is_arith_sort(st, st->dag->nodes[ch].sort_id) && st->aff_ready[ch] == 0u) {
            st->lin_stk[sp] = ch << 1u; sp += 1u;
          }
        }
      }
    } else if (!cdclt_linearize_one(st, u)) { return false; }
  }
  return st->aff_ready[root] != 0u;
}

bool cdclt_sync_arith_eq_vars(CdclTState * st) {
  if (st->lira_ctx == 0ULL) { return true; }
  if (st->lira_eg_scrub > st->eg->n_terms) { st->lira_eg_scrub = st->eg->n_terms; }
  while (st->lira_eg_scrub < st->eg->n_terms) {
    u32 e = st->lira_eg_scrub; st->lira_eg_scrub = e + 1u;
    u32 c = st->eg->const_rep[e];
    if (c < st->eg->n_terms) {
      u32 ct = st->eg->node_term[c];
      if (ct != st->dag->true_term && ct != st->dag->false_term) {
        st->eg->const_rep[e] = CPC_NONE_ID;
      }
    }
  }
  while (st->lira_bound_vars < st->n_vars) {
    u32 v = st->lira_bound_vars + 1u; st->lira_bound_vars = v;
    AtomInfo const & at = st->atoms[v];
    if (at.kind != ATOM_EQ || st->var_pos_hyp[v] != CPC_NONE_ID) { continue; }
    u32 eq_tid = at.term_id;
    u32 ut = (at.lhs_eid < st->eg->n_terms) ? st->eg->node_term[at.lhs_eid] : CPC_NONE_ID;
    u32 vt = (at.rhs_or_ctor < st->eg->n_terms) ? st->eg->node_term[at.rhs_or_ctor] : CPC_NONE_ID;
    if (eq_tid < st->dag->n_nodes && node_op(st->dag->nodes[eq_tid]) == OP_EQ &&
        node_ar(st->dag->nodes[eq_tid]) == AR_INLINE2) {
      ut = st->dag->nodes[eq_tid].a0; vt = st->dag->nodes[eq_tid].a1;
    }
    if (ut == CPC_NONE_ID || vt == CPC_NONE_ID ||
        !cdclt_is_arith_sort(st, st->dag->nodes[ut].sort_id)) continue;
    if (!cd_ensure_aff_subdag(st, ut) || !cd_ensure_aff_subdag(st, vt)) { return false; }
    cd_acc_reset(st);
    if (!cd_lira_acc_add_aff(st, ut, &st->br_one) || !cd_lira_acc_add_aff(st, vt, &st->br_neg1))
      return false;
    if (st->acc_len == 0u && st->acc_c.num == BI_ZERO && ut == vt && eq_tid != CPC_NONE_ID) {
      if (!cdclt_cpcp_emit_refl_cc(st, ut, eq_tid, static_cast<i32>(v))) { return false; }
    } else if (st->acc_len == 0u && st->acc_c.num != BI_ZERO) {
      i32 nv = -static_cast<i32>(v);
      if (eq_tid == CPC_NONE_ID || !cd_lira_emit_const_lfk(st, eq_tid, nv, false))
        cdclt_queue_ext_unit(st, nv);
    } else {
      u32 hp = cd_lira_commit_hyp(st, 2u, static_cast<i32>(v), eq_tid);
      if (hp == CPC_NONE_ID) { return false; }
      st->var_pos_hyp[v] = hp;
    }
  }
  return true;
}

bool cdclt_lira_emit_const_neq(CdclTState * st, u32 eq_tid, i32 eq_v) {
  if (st->lira_ctx == 0ULL || eq_v <= 0 || eq_tid >= st->dag->n_nodes) { return false; }
  NodeRec const & nd = st->dag->nodes[eq_tid];
  if (node_op(nd) != OP_EQ || node_ar(nd) != AR_INLINE2) { return false; }
  u32 ut = nd.a0, vt = nd.a1;
  if (!cdclt_is_arith_sort(st, st->dag->nodes[ut].sort_id) ||
      !cd_ensure_aff_subdag(st, ut) || !cd_ensure_aff_subdag(st, vt)) { return false; }
  cd_acc_reset(st);
  if (!cd_lira_acc_add_aff(st, ut, &st->br_one) || !cd_lira_acc_add_aff(st, vt, &st->br_neg1))
    return false;
  if (st->acc_len == 0u && st->acc_c.num != BI_ZERO &&
      cd_lira_emit_const_lfk(st, eq_tid, -eq_v, false)) {
    return true;
  }
  if (!cdclt_sync_arith_eq_vars(st)) { return false; }
  u32 hp = st->var_pos_hyp[static_cast<u32>(eq_v)];
  if (hp == CPC_NONE_ID || !cdclt_ensure_dag(st, 8u, 8u)) { return false; }
  u32 concl = cdclt_mk_not(st->dag, eq_tid), aoff = (st->n_aux_bytes + 7u) & (~7u);
  if (concl == CPC_NONE_ID || !cdclt_ensure_aux(st, aoff + 4096u)) { return false; }
  ::sundance::lira::LiraStepEmitReq * req = reinterpret_cast<::sundance::lira::LiraStepEmitReq *>(
      st->arena.alloc_bytes(sizeof(::sundance::lira::LiraStepEmitReq), 8ULL));
  if (req == nullptr || sundance_lira_push(st->lira_ctx) == 0u) { return false; }
  bool ok = false;
  sundance_lira_assert_hyp(st->lira_ctx, hp);
  if (sundance_lira_check_lra(st->lira_ctx) == SOLVE_UNSAT) {
    u32 nc = sundance_lira_extract_conflict_lits(st->lira_ctx, st->i32_scr, 4u);
    if (nc == 1u && st->i32_scr[0] == -eq_v) {
      for (u32 z = st->n_aux_bytes; z < aoff; z = z + 1u) { st->aux_bytes[z] = 0u; }
      req->prob_lits = st->prob_lits; req->var_tid_map = nullptr; req->aux_base_off = aoff;
      req->allow_ord1 = 0u; req->n_prob_lits = st->n_prob_lits;
      req->arith_sort = (st->dag->nodes[ut].sort_id == st->real_sort) ? 1u : 0u;
      u64 w = sundance_lira_emit_step_aux(st->lira_ctx, st->aux_bytes + aoff,
                                          st->cap_aux_bytes - aoff, req, st->u32_scr);
      if (w != 0ULL) {
        st->n_aux_bytes = aoff + static_cast<u32>(w); st->last_non_cc_aux = st->n_aux_bytes;
        st->i32_scr[0] = -eq_v;
        ok = cdclt_emit_step_full(st, st->u32_scr[0], concl, 0u, &st->u32_scr[2], st->u32_scr[1]) &&
             cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u);
        if (ok) { cdclt_queue_ext_unit(st, -eq_v); }
      }
    }
  }
  sundance_lira_backtrack(st->lira_ctx, st->decision_level);
  return ok && st->cpcp_failed == 0u;
}

void cdclt_lira_capture_eg_wit(CdclTState * st) {
  if (st->lira_ctx == 0ULL || st->raw_wit_ptr == nullptr || st->raw_wit_cap < 32ULL ||
      st->eg->conflict_diseq_lit != 0 || st->eg->n_merge_log == 0u) { return; }
  if (!cdclt_sync_arith_eq_vars(st)) { return; }
  u32 ml = st->eg->n_merge_log - 1u;
  u32 u = st->eg->merge_log[ml].lhs, v = st->eg->merge_log[ml].rhs;
  if (u >= st->eg->n_terms || v >= st->eg->n_terms) { return; }
  u32 tu = st->eg->node_term[u], tv = st->eg->node_term[v];
  if (tu == CPC_NONE_ID || tv == CPC_NONE_ID ||
      !cdclt_is_arith_sort(st, st->dag->nodes[tu].sort_id) ||
      !cd_ensure_aff_subdag(st, tu) || !cd_ensure_aff_subdag(st, tv)) { return; }
  cd_acc_reset(st);
  if (!cd_lira_acc_add_aff(st, tu, &st->br_one) || !cd_lira_acc_add_aff(st, tv, &st->br_neg1) ||
      st->acc_len == 0u) { return; }
  if (sundance_lira_push(st->lira_ctx) == 0u) { return; }
  u32 hp = cd_lira_commit_hyp(st, 2u, 0, CPC_NONE_ID);
  if (hp != CPC_NONE_ID) {
    sundance_lira_assert_hyp(st->lira_ctx, hp);
    if (sundance_lira_check_lira(st->lira_ctx) == SOLVE_UNSAT) {
      sundance_lira_emit_witness(st->lira_ctx, st->raw_wit_ptr, st->raw_wit_cap, 1u);
    }
  }
  sundance_lira_backtrack(st->lira_ctx, st->decision_level);
}

i32 cdclt_encode_arith_atom(CdclTState * st, u32 sub) {
  DagView * d = st->dag;
  u32 a0 = d->nodes[sub].a0, a1 = d->nodes[sub].a1, oa = d->nodes[sub].op_ar;
  u32 op = oa & 0xFFFFu, ar = oa >> 16u;
  if (op == 0x0032u && ar == AR_INLINE1) {
    u32 k = cd_get_to_int_lvar(st, a0);
    if (k == CPC_NONE_ID || !cdclt_ensure_dag(st, 8u, 8u) || !cdclt_ensure_vars(st, 4u)) {
      return 0;
    }
    u32 ti_t = dag_mk_node(d, 0x0031u, AR_INLINE1, a0, 0u, st->int_sort);
    u32 tr_t = (ti_t != CPC_NONE_ID) ? dag_mk_node(d, 0x0030u, AR_INLINE1, ti_t, 0u, st->real_sort)
                                     : CPC_NONE_ID;
    u32 le_t = (tr_t != CPC_NONE_ID) ? dag_mk_node(d, 0x003Au, AR_INLINE2, a0, tr_t, d->bool_sort)
                                     : CPC_NONE_ID;
    i32 vle = (le_t != CPC_NONE_ID) ? cd_mk_cmp_var(st, le_t, a0, tr_t, false) : 0;
    i32 v = (vle > 0) ? cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub) : 0;
    if (v <= 0) { return 0; }
    st->i32_scr[0] = -v; st->i32_scr[1] = vle; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    st->i32_scr[0] = v; st->i32_scr[1] = -vle; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    return v;
  }
  bool strict = (op == 0x002Au || op == 0x002Cu || op == 0x003Bu || op == 0x003Du);
  bool swap = (op == 0x002Bu || op == 0x002Cu || op == 0x003Cu || op == 0x003Du);
  if (ar == AR_INLINE2 && op != OP_EQ) {
    return cd_mk_cmp_var(st, sub, swap ? a1 : a0, swap ? a0 : a1, strict);
  }
  if (ar != AR_POOLED || a1 < 2u || !cdclt_ensure_dag(st, a1 * 2u + 8u, a1 * 2u + 8u) ||
      !cdclt_ensure_vars(st, a1 + 4u)) { return 0; }
  u32 np = a1 - 1u;
  i32 gv = cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, sub);
  if (gv <= 0) { return 0; }
  st->scratch_lits[0] = gv;
  for (u32 i = 0u; i < np; i = i + 1u) {
    u32 c0 = d->pool[st->dag->nodes[sub].a0 + i], c1 = d->pool[st->dag->nodes[sub].a0 + i + 1u];
    i32 pv = 0;
    if (op == OP_EQ) {
      u32 le = eg_import_dag_term(st->eg, d, c0), re = eg_import_dag_term(st->eg, d, c1);
      pf_sync_from_egraph(st->pf, st->eg);
      pv = (le != CPC_NONE_ID && re != CPC_NONE_ID) ? cdclt_mk_eq_lit_eids(st, le, re) : 0;
    } else {
      u32 lhs = swap ? c1 : c0, rhs = swap ? c0 : c1;
      bool is_r = (d->nodes[lhs].sort_id == st->real_sort);
      u32 bop = strict ? (is_r ? 0x003Bu : 0x002Au) : (is_r ? 0x003Au : 0x0029u);
      u32 pt = dag_mk_node(d, bop, AR_INLINE2, lhs, rhs, d->bool_sort);
      pv = (pt != CPC_NONE_ID) ? cd_mk_cmp_var(st, pt, lhs, rhs, strict) : 0;
    }
    if (pv <= 0) { return 0; }
    st->i32_scr[0] = -gv; st->i32_scr[1] = pv; cdclt_queue_ext_clause(st, st->i32_scr, 2u);
    st->scratch_lits[1u + i] = -pv;
  }
  cdclt_queue_ext_clause(st, st->scratch_lits, np + 1u);
  return gv;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdclt_lira_b "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

bool cd_lira_br_op(CdclTState * st, BigRat * out, const BigRat * a, const BigRat * b, u32 op);
bool cd_ensure_aff_subdag(CdclTState * st, u32 root);
u32  cdclt_intern_prob_lit(CdclTState * st, u64 val);
u32  cdclt_mk_int_u64(CdclTState * st, u64 mag, bool neg);

static bool cd_record_bb_leaves(CdclTState * st, const i32 * cl_lits, const u32 * base_dt, u32 nc) {
  st->lira_u64_scr[0] = 0ULL;
  u32 n_fn = sundance_lira_get_bb_node(st->lira_ctx, 0u, st->u32_scr, &st->lira_u64_scr[0]);
  if (n_fn < 2u || n_fn > 4096u || !cdclt_ensure_dag(st, n_fn * 4u + 16u, n_fn * 4u + 16u) ||
      !cdclt_ensure_vars(st, n_fn + 8u)) { return false; }
  u32 * buf = reinterpret_cast<u32 *>(
      st->arena.alloc_bytes(static_cast<u64>(5u * n_fn + 2u * nc + 512u) * 4ULL, 4ULL));
  if (buf == nullptr) { return false; }
  u32 * sp_pos = buf, * sp_neg = sp_pos + n_fn, * sp_v = sp_neg + n_fn;
  u32 * sp_l = sp_v + n_fn, * sp_r = sp_l + n_fn, * dfs_n = sp_r + n_fn;
  u32 * dfs_p = dfs_n + 72u, * pth_n = dfs_p + 72u, * pth_d = pth_n + 72u;
  u32 * l_dt = pth_d + 72u; i32 * l_cl = reinterpret_cast<i32 *>(l_dt + nc + 72u);
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (sundance_lira_get_bb_node(st->lira_ctx, i, st->u32_scr, &st->lira_u64_scr[0]) != n_fn) {
      return false;
    }
    if (st->u32_scr[0] == 0u) { sp_l[i] = CPC_NONE_ID; sp_r[i] = CPC_NONE_ID; continue; }
    u32 vtid = st->u32_scr[1]; u64 mag_out = st->lira_u64_scr[0];
    if (vtid >= st->dag->n_nodes || st->u32_scr[2] >= i || st->u32_scr[3] >= i ||
        st->dag->nodes[vtid].sort_id != st->int_sort) { return false; }
    u32 kt = cdclt_mk_int_u64(st, mag_out, (st->u32_scr[4] != 0u) && (mag_out != 0ULL));
    u32 at = (kt != CPC_NONE_ID)
               ? dag_mk_node(st->dag, 0x0029u, AR_INLINE2, vtid, kt, st->dag->bool_sort)
               : CPC_NONE_ID;
    u32 nt = (at != CPC_NONE_ID) ? cdclt_mk_not(st->dag, at) : CPC_NONE_ID;
    i32 sv = (nt != CPC_NONE_ID) ? cdclt_new_var(st, ATOM_BOOL, CPC_NONE_ID, 0u, at) : 0;
    if (sv <= 0) { return false; }
    sp_pos[i] = at; sp_neg[i] = nt; sp_v[i] = static_cast<u32>(sv);
    sp_l[i] = st->u32_scr[2]; sp_r[i] = st->u32_scr[3];
  }
  dfs_n[0] = n_fn - 1u; dfs_p[0] = 0u; u32 sp = 1u, depth = 0u;
  ::sundance::lira::LiraStepEmitReq * req = reinterpret_cast<::sundance::lira::LiraStepEmitReq *>(
      st->arena.alloc_bytes(sizeof(::sundance::lira::LiraStepEmitReq), 8ULL));
  if (req == nullptr) { return false; }
  while (sp > 0u) {
    u32 idx = dfs_n[sp - 1u], ph = dfs_p[sp - 1u];
    if (sp_l[idx] == CPC_NONE_ID) {
      if (depth == 0u) { return false; }
      for (u32 j = 0u; j < nc; j = j + 1u) { l_dt[j] = base_dt[j]; l_cl[j] = cl_lits[j]; }
      for (u32 k = 0u; k < depth; k = k + 1u) {
        u32 sn = pth_n[k], sd = pth_d[k];
        l_dt[nc + k] = (sd == 0u) ? sp_neg[sn] : sp_pos[sn];
        l_cl[nc + k] = (sd == 0u) ? -static_cast<i32>(sp_v[sn]) : static_cast<i32>(sp_v[sn]);
      }
      u32 tcl = nc + depth;
      if (!cdclt_ensure_dag(st, 8u, tcl + 8u)) { return false; }
      u32 lc = cdclt_cpcp_mk_pooled_or(st->dag, l_dt, tcl);
      u32 aoff = (st->n_aux_bytes + 7u) & (~7u);
      if (lc == CPC_NONE_ID || !cdclt_ensure_aux(st, aoff + 65536u + tcl * 128u)) { return false; }
      for (u32 z = st->n_aux_bytes; z < aoff; z = z + 1u) { st->aux_bytes[z] = 0u; }
      req->prob_lits = st->prob_lits; req->var_tid_map = nullptr;
      req->aux_base_off = aoff; req->allow_ord1 = 0u;
      req->arith_sort = 1u; req->n_prob_lits = st->n_prob_lits;
      u64 w = sundance_lira_emit_bb_leaf_aux(st->lira_ctx, idx, st->aux_bytes + aoff,
                                             st->cap_aux_bytes - aoff, req, st->u32_scr);
      if (w == 0ULL) { return false; }
      st->n_aux_bytes = aoff + static_cast<u32>(w); st->last_non_cc_aux = st->n_aux_bytes;
      if (!cdclt_emit_step_full(st, st->u32_scr[0], lc, 0u, &st->u32_scr[2], st->u32_scr[1]) ||
          !cdclt_cpcp_add_base_cl(st, l_cl, tcl)) { return false; }
      sp -= 1u;
    } else if (ph == 0u) {
      if (depth >= 64u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 1u; pth_n[depth] = idx; pth_d[depth] = 0u; depth += 1u;
      dfs_n[sp] = sp_l[idx]; dfs_p[sp] = 0u; sp += 1u;
    } else if (ph == 1u) {
      if (depth == 0u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 2u; pth_n[depth - 1u] = idx; pth_d[depth - 1u] = 1u;
      dfs_n[sp] = sp_r[idx]; dfs_p[sp] = 0u; sp += 1u;
    } else { depth -= 1u; sp -= 1u; }
  }
  return true;
}

static bool cd_emit_lira_cpcp_step(CdclTState * st, const i32 * cl_lits, u32 nc) {
  if (st->cpcp_mode == 0u) { return true; }
  u32 n_mags = sundance_lira_get_bb_split_mags(st->lira_ctx, nullptr, 0u);
  if (n_mags == CPC_NONE_ID || n_mags > 4096u) { return false; }
  if (n_mags > 0u) {
    if (n_mags > st->cap_limb_scr) {
      u64 * nl = reinterpret_cast<u64 *>(
          st->arena.alloc_bytes(static_cast<u64>(n_mags + 16u) * 8ULL, 8ULL));
      if (nl == nullptr) { return false; }
      st->limb_scr = nl; st->cap_limb_scr = n_mags + 16u;
    }
    sundance_lira_get_bb_split_mags(st->lira_ctx, st->limb_scr, n_mags);
    for (u32 i = 0u; i < n_mags; i = i + 1u) {
      if (cdclt_intern_prob_lit(st, st->limb_scr[i]) == CPC_NONE_ID) { return false; }
    }
  }
  if (!cdclt_ensure_dag(st, nc * 2u + 16u, nc + 16u)) { return false; }
  u32 concl = st->dag->false_term, asort = 2u;
  if (nc > 0u) {
    if (nc > st->cap_scratch_tids) { return false; }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      i32 l = cl_lits[i]; u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
      u32 atid = (v <= st->n_vars) ? st->atoms[v].term_id : CPC_NONE_ID;
      if (atid >= st->dag->n_nodes || node_ar(st->dag->nodes[atid]) != AR_INLINE2) { return false; }
      u32 cs = (st->dag->nodes[st->dag->nodes[atid].a0].sort_id == st->real_sort) ? 1u : 0u;
      asort = (asort == 2u) ? cs : ((asort != cs) ? 1u : asort);
      u32 dt = (l > 0) ? atid : cdclt_mk_not(st->dag, atid);
      if (dt == CPC_NONE_ID) { return false; }
      st->scratch_tids[i] = dt;
    }
    concl = cdclt_cpcp_mk_pooled_or(st->dag, st->scratch_tids, nc);
  }
  if (concl == CPC_NONE_ID) { return false; }
  st->lira_u64_scr[0] = 0ULL;
  u32 n_fn = sundance_lira_get_bb_node(st->lira_ctx, 0u, st->u32_scr, &st->lira_u64_scr[0]);
  u32 aoff = (st->n_aux_bytes + 7u) & (~7u);
  u32 need_aux = aoff + 131072u + nc * 128u + n_fn * 256u;
  if (!cdclt_ensure_aux(st, need_aux) && !cdclt_ensure_aux(st, aoff + 32768u)) { return false; }
  ::sundance::lira::LiraStepEmitReq * req = reinterpret_cast<::sundance::lira::LiraStepEmitReq *>(
      st->arena.alloc_bytes(sizeof(::sundance::lira::LiraStepEmitReq), 8ULL));
  if (req == nullptr) { return false; }
  for (u32 z = st->n_aux_bytes; z < aoff; z = z + 1u) { st->aux_bytes[z] = 0u; }
  req->prob_lits = st->prob_lits; req->var_tid_map = nullptr; req->aux_base_off = aoff;
  req->allow_ord1 = (st->logic_id == 7u && nc <= 8u) ? 1u : 0u;
  req->arith_sort = (asort == 2u) ? 0u : asort; req->n_prob_lits = st->n_prob_lits;
  u64 w = sundance_lira_emit_step_aux(st->lira_ctx, st->aux_bytes + aoff,
                                      st->cap_aux_bytes - aoff, req, st->u32_scr);
  if (w == 0ULL) { return cd_record_bb_leaves(st, cl_lits, st->scratch_tids, nc); }
  st->n_aux_bytes = aoff + static_cast<u32>(w); st->last_non_cc_aux = st->n_aux_bytes;
  if (!cdclt_emit_step_full(st, st->u32_scr[0], concl, 0u, &st->u32_scr[2], st->u32_scr[1])) {
    return false;
  }
  if (nc == 0u && st->saw_top_false == 0u) {
    st->saw_top_false = 1u;
    st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
  }
  return (nc == 0u) ? true : cdclt_cpcp_add_base_cl(st, cl_lits, nc);
}

void cdclt_record_lira_conflict(CdclTState * st) {
  if (st->raw_wit_ptr != nullptr && st->raw_wit_cap >= 32ULL) {
    sundance_lira_emit_witness(st->lira_ctx, st->raw_wit_ptr, st->raw_wit_cap, 1u);
  }
  u32 max_c = st->cap_vars + 16u;
  if (max_c > st->cap_lira_conf) {
    u32 ncap = (st->cap_lira_conf < 1024u) ? 1024u : (st->cap_lira_conf * 2u);
    if (ncap < max_c) { ncap = max_c + 256u; }
    i32 * nb = reinterpret_cast<i32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (nb != nullptr) { st->lira_conf_lits = nb; st->cap_lira_conf = ncap; }
  }
  i32 * cp = st->lira_conf_lits;
  if (cp == nullptr) { cp = st->scratch_lits; max_c = st->cap_vars; }
  else { max_c = st->cap_lira_conf; }
  u32 nc = sundance_lira_extract_conflict_lits(st->lira_ctx, cp, max_c);
  if (nc == 0u && st->decision_level != 0u) { st->theory_incomplete = 1u; return; }
  if (!cd_emit_lira_cpcp_step(st, cp, nc)) { st->cpcp_unprovable = 1u; }
  cdclt_queue_ext_clause(st, cp, nc);
  st->stat_conflicts += 1ULL;
}

static bool cd_eval_aff_br(CdclTState * st, u32 tid, BigRat * out) {
  if (tid >= st->eg->cap_dag_terms) { return false; }
  if (st->aff_ready[tid] == 0u && !cd_ensure_aff_subdag(st, tid)) { return false; }
  CdAffForm const * f = &st->aff[tid]; *out = f->c;
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    CdAffTerm const * t = &st->aff_terms[f->off + i];
    if (sundance_lira_get_model_bignum(st->lira_ctx, t->var, st->lira_u64_scr) == 0u) {
      return false;
    }
    st->br_s[3].num = st->lira_u64_scr[0]; st->br_s[3].den = st->lira_u64_scr[1];
    if (!cd_lira_br_op(st, &st->br_s[4], &t->c, &st->br_s[3], 2u) ||
        !cd_lira_br_op(st, out, out, &st->br_s[4], 0u)) {
      return false;
    }
  }
  return true;
}

static bool cd_emit_excl_pair(CdclTState * st, u32 eq_tid, u32 lt_tid, u32 u, u32 v, u32 is_gt) {
  if (st->cpcp_mode == 0u || eq_tid == CPC_NONE_ID || lt_tid == CPC_NONE_ID) {
    cdclt_queue_ext_clause(st, st->i32_scr, 2u); return true;
  }
  if (!cdclt_ensure_dag(st, 8u, 8u)) { return false; }
  u32 neq = cdclt_mk_not(st->dag, eq_tid), nlt = cdclt_mk_not(st->dag, lt_tid);
  u32 concl = (neq != CPC_NONE_ID && nlt != CPC_NONE_ID)
                ? cdclt_mk_or2(st->dag, neq, nlt) : CPC_NONE_ID;
  u32 aoff = (st->n_aux_bytes + 7u) & (~7u);
  if (concl == CPC_NONE_ID || !cdclt_ensure_aux(st, aoff + 192u)) { return false; }
  for (u32 z = st->n_aux_bytes; z < aoff; z = z + 1u) { st->aux_bytes[z] = 0u; }
  u32 asort = (st->dag->nodes[u].sort_id == st->real_sort) ? 1u : 0u;
  u32 w = sundance_lira_emit_excl_lfk(aoff, asort | (is_gt << 1u), u, v,
                                      st->aux_bytes + aoff, st->u32_scr);
  if (w == 0u) { return false; }
  st->n_aux_bytes = aoff + w; st->last_non_cc_aux = aoff + w;
  cdclt_emit_step(st, STEP_SUB_LFK, concl, st->u32_scr, 4u);
  if (!cdclt_cpcp_add_base_cl(st, st->i32_scr, 2u)) { return false; }
  cdclt_queue_ext_clause(st, st->i32_scr, 2u);
  return st->cpcp_failed == 0u;
}

static bool cd_split_trichotomy(CdclTState * st, u32 eq_var, u32 u_tid, u32 v_tid) {
  if (!cdclt_ensure_dag(st, 8u, 8u) || !cdclt_ensure_vars(st, 4u)) {
    st->theory_incomplete = 1u; return false;
  }
  u32 lt_op = (st->dag->nodes[u_tid].sort_id == st->real_sort) ? 0x003Bu : 0x002Au;
  u32 lt_t = dag_mk_node(st->dag, lt_op, AR_INLINE2, u_tid, v_tid, st->dag->bool_sort);
  u32 gt_t = dag_mk_node(st->dag, lt_op, AR_INLINE2, v_tid, u_tid, st->dag->bool_sort);
  i32 vlt = (lt_t != CPC_NONE_ID) ? cdclt_encode_arith_atom(st, lt_t) : 0;
  i32 vgt = (gt_t != CPC_NONE_ID) ? cdclt_encode_arith_atom(st, gt_t) : 0;
  if (vlt <= 0 || vgt <= 0) { st->theory_incomplete = 1u; return false; }
  st->eq_trich_done[eq_var] = 1u;
  i32 veq = static_cast<i32>(eq_var);
  st->i32_scr[0] = veq; st->i32_scr[1] = vlt; st->i32_scr[2] = vgt;
  cdclt_queue_ext_clause(st, st->i32_scr, 3u);
  u32 eq_tid = st->atoms[eq_var].term_id;
  if (eq_tid < st->dag->n_nodes && st->dag->nodes[eq_tid].a0 == u_tid &&
      st->dag->nodes[eq_tid].a1 == v_tid) {
    st->i32_scr[0] = -veq; st->i32_scr[1] = -vlt;
    cd_emit_excl_pair(st, eq_tid, lt_t, u_tid, v_tid, 0u);
    st->i32_scr[0] = -veq; st->i32_scr[1] = -vgt;
    cd_emit_excl_pair(st, eq_tid, gt_t, u_tid, v_tid, 1u);
  }
  return true;
}

bool cdclt_lira_check_model(CdclTState * st) {
  if (!cdclt_sync_arith_eq_vars(st)) { st->theory_incomplete = 1u; return false; }
  u64 lrc = sundance_lira_check_lira(st->lira_ctx);
  if (lrc == SOLVE_UNKNOWN) {
    if (st->decision_level > 0u) {
      u32 dl_cnt = 0u;
      for (u32 i = 0u; i < st->sat.trail_len && dl_cnt < st->cap_vars; i = i + 1u) {
        u32 ul = st->sat.trail[i], v = ul >> 1u;
        if (st->sat.var_rsn[v] == 0u && st->sat.var_lvl[v] > 0u) {
          st->scratch_lits[dl_cnt] = -::sundance::cdcl::cdcl_to_i32(ul);
          dl_cnt += 1u;
        }
      }
      if (dl_cnt > 0u) {
        st->cpcp_unprovable = st->cpcp_unprovable | 2u;
        cdclt_queue_ext_clause(st, st->scratch_lits, dl_cnt);
        return false;
      }
    }
    st->theory_incomplete = 1u; return false;
  }
  if (lrc == SOLVE_UNSAT) { cdclt_record_lira_conflict(st); return false; }
  st->lira_dirty = 0u;
  for (u32 e = 0u; e < st->eg->n_terms; e = e + 1u) {
    u32 r = eg_find(st->eg, e);
    if (e == r) { continue; }
    u32 te = st->eg->node_term[e], tr = st->eg->node_term[r];
    if (te == CPC_NONE_ID || tr == CPC_NONE_ID ||
        !cdclt_is_arith_sort(st, st->dag->nodes[te].sort_id)) { continue; }
    if (!cd_eval_aff_br(st, te, &st->br_s[0]) || !cd_eval_aff_br(st, tr, &st->br_s[1])) {
      continue;
    }
    if (br_cmp(st->bi_pool, &st->br_s[0], &st->br_s[1]) != 0) {
      i32 eqv = cdclt_mk_eq_lit_eids(st, e, r);
      if (eqv <= 0 || !cdclt_sync_arith_eq_vars(st)) { st->theory_incomplete = 1u; return false; }
      if (st->assignments[static_cast<u32>(eqv)] <= 0) {
        cdclt_cpcp_emit_cc_step(st, false, e, r, eqv);
      }
      return false;
    }
  }
  u32 snap_v = st->n_vars;
  for (u32 v = 1u; v <= snap_v; v = v + 1u) {
    if (st->atoms[v].kind != ATOM_EQ || st->assignments[v] >= 0 || st->eq_trich_done[v] != 0u) {
      continue;
    }
    u32 eq_tid = st->atoms[v].term_id;
    u32 ut = (eq_tid < st->dag->n_nodes) ? st->dag->nodes[eq_tid].a0
           : st->eg->node_term[st->atoms[v].lhs_eid];
    u32 vt = (eq_tid < st->dag->n_nodes) ? st->dag->nodes[eq_tid].a1
           : st->eg->node_term[st->atoms[v].rhs_or_ctor];
    if (ut == CPC_NONE_ID || vt == CPC_NONE_ID ||
        !cdclt_is_arith_sort(st, st->dag->nodes[ut].sort_id)) { continue; }
    if (!cd_eval_aff_br(st, ut, &st->br_s[0]) || !cd_eval_aff_br(st, vt, &st->br_s[1])) {
      continue;
    }
    if (br_cmp(st->bi_pool, &st->br_s[0], &st->br_s[1]) == 0) {
      cd_split_trichotomy(st, v, ut, vt); return false;
    }
  }
  u32 snap_e = st->eg->n_terms;
  bool full_no = (st->at != nullptr && (st->at->n_selects + st->at->n_stores) > 0u) ||
                 st->dq->n_quants > 0u || st->dq->n_dt_sorts > 0u || st->n_dist_cliques > 0u;
  for (u32 e1 = 0u; e1 < snap_e; e1 = e1 + 1u) {
    if (eg_find(st->eg, e1) != e1) { continue; }
    if (!full_no && st->eg->use_head[e1] == CPC_NONE_ID &&
        st->eg->diseq_head[e1] == CPC_NONE_ID) { continue; }
    u32 t1 = st->eg->node_term[e1];
    if (t1 == CPC_NONE_ID || !cdclt_is_arith_sort(st, st->dag->nodes[t1].sort_id)) { continue; }
    if (!cd_eval_aff_br(st, t1, &st->br_s[0])) { continue; }
    for (u32 e2 = e1 + 1u; e2 < snap_e; e2 = e2 + 1u) {
      if (eg_find(st->eg, e2) != e2) { continue; }
      if (!full_no && st->eg->use_head[e2] == CPC_NONE_ID &&
          st->eg->diseq_head[e2] == CPC_NONE_ID) { continue; }
      u32 t2 = st->eg->node_term[e2];
      if (t2 == CPC_NONE_ID || st->dag->nodes[t2].sort_id != st->dag->nodes[t1].sort_id) {
        continue;
      }
      if (!cd_eval_aff_br(st, t2, &st->br_s[1]) ||
          br_cmp(st->bi_pool, &st->br_s[0], &st->br_s[1]) != 0) { continue; }
      i32 eqv = cdclt_mk_eq_lit_eids(st, e1, e2);
      if (eqv <= 0 || !cdclt_sync_arith_eq_vars(st)) { st->theory_incomplete = 1u; return false; }
      u32 uv = static_cast<u32>(eqv);
      if (st->assignments[uv] == 0) { return false; }
      if (st->assignments[uv] < 0 && st->eq_trich_done[uv] == 0u) {
        u32 eq_tid = st->atoms[uv].term_id;
        u32 ut = (eq_tid < st->dag->n_nodes) ? st->dag->nodes[eq_tid].a0 : t1;
        u32 vt = (eq_tid < st->dag->n_nodes) ? st->dag->nodes[eq_tid].a1 : t2;
        cd_split_trichotomy(st, uv, ut, vt); return false;
      }
    }
  }
  if (st->has_nl_purified != 0u) { st->theory_incomplete = 1u; }
  return true;
}

static u32 cd_intern_model_rat(CdclTState * st, BigRat * br) {
  for (u32 k = 0u; k < st->n_rats; k = k + 1u) {
    st->br_s[2].num = st->rat_nums[k]; st->br_s[2].den = st->rat_dens[k];
    i64 c = br_cmp(st->bi_pool, br, &st->br_s[2]);
    if (c == -2) { return CPC_NONE_ID; }
    if (c == 0) { return st->rat_eids[k]; }
  }
  if (st->n_rats >= st->cap_rats) {
    u32 nc = (st->cap_rats < 64u) ? 64u : (st->cap_rats * 2u);
    u32 * ne = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 4ULL, 4ULL));
    u64 * nn = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    u64 * nd = reinterpret_cast<u64 *>(st->arena.alloc_bytes(static_cast<u64>(nc) * 8ULL, 8ULL));
    if (ne == nullptr || nn == nullptr || nd == nullptr) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < st->n_rats; i = i + 1u) {
      ne[i] = st->rat_eids[i]; nn[i] = st->rat_nums[i]; nd[i] = st->rat_dens[i];
    }
    st->rat_eids = ne; st->rat_nums = nn; st->rat_dens = nd; st->cap_rats = nc;
  }
  u32 idx = st->n_rats, eid = idx + 1u;
  st->rat_eids[idx] = eid; st->rat_nums[idx] = br->num; st->rat_dens[idx] = br->den;
  st->n_rats = idx + 1u;
  return eid;
}

u32 cdclt_lira_term_val_eid(CdclTState * st, u32 tid) {
  if (tid == CPC_NONE_ID || !cd_eval_aff_br(st, tid, &st->br_s[0])) { return 1u; }
  u32 eid = cd_intern_model_rat(st, &st->br_s[0]);
  return (eid == CPC_NONE_ID) ? 1u : eid;
}

static u64 cd_write_kind5_rat(CdclTState * st, u32 eid, const BigRat * val, u8 * dst, u64 cap) {
  if (val->num == BI_ZERO) {
    if (cap < 24ULL) { return 0ULL; }
    cdclt_wr_u32_le(dst, 0ULL, eid); cdclt_wr_u32_le(dst, 4ULL, 5u);
    cdclt_wr_u32_le(dst, 8ULL, 0u);  cdclt_wr_u32_le(dst, 12ULL, 1u);
    cdclt_wr_u32_le(dst, 16ULL, 1u); cdclt_wr_u32_le(dst, 20ULL, 0u);
    return 24ULL;
  }
  if (sundance_lira_unpack_rat_limbs(st->lira_ctx, val, st->limb_scr,
                                     st->limb_scr + 256u, 256u, st->u32_scr) == 0u) {
    return 0ULL;
  }
  u32 neg = st->u32_scr[0], nn = st->u32_scr[1], dn = st->u32_scr[2];
  u64 need = 16ULL + static_cast<u64>(nn + dn) * 8ULL;
  if (dn == 0u || need > cap) { return 0ULL; }
  cdclt_wr_u32_le(dst, 0ULL, eid); cdclt_wr_u32_le(dst, 4ULL, 5u);
  cdclt_wr_u32_le(dst, 8ULL, nn | (neg != 0u ? 0x80000000u : 0u));
  cdclt_wr_u32_le(dst, 12ULL, dn);
  u64 off = 16ULL;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    cdclt_wr_u32_le(dst, off, static_cast<u32>(st->limb_scr[i] & 0xFFFFFFFFULL));
    cdclt_wr_u32_le(dst, off + 4ULL, static_cast<u32>(st->limb_scr[i] >> 32ULL));
    off += 8ULL;
  }
  for (u32 i = 0u; i < dn; i = i + 1u) {
    cdclt_wr_u32_le(dst, off, static_cast<u32>(st->limb_scr[256u + i] & 0xFFFFFFFFULL));
    cdclt_wr_u32_le(dst, off + 4ULL, static_cast<u32>(st->limb_scr[256u + i] >> 32ULL));
    off += 8ULL;
  }
  return off;
}

u64 cdclt_lira_emit_model_rats(CdclTState * st, u8 * dst, u64 cap, u64 pos) {
  st->br_s[0] = st->br_zero;
  for (u32 k = 0u; k < st->n_rats; k = k + 1u) {
    st->br_s[1].num = st->rat_nums[k]; st->br_s[1].den = st->rat_dens[k];
    u64 w = cd_write_kind5_rat(st, st->rat_eids[k], &st->br_s[1], dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos += w; st->u32_scr[15] += 1u;
    if (br_cmp(st->bi_pool, &st->br_s[1], &st->br_s[0]) < 0) { st->br_s[0] = st->br_s[1]; }
  }
  u64 fl = br_floor(st->bi_pool, &st->br_s[0]);
  u64 step_neg = bi_from_i64(st->bi_pool, -1024LL);
  u64 cur_f = (fl != BI_OOM && step_neg != BI_OOM) ? bi_add(st->bi_pool, fl, step_neg) : BI_OOM;
  for (u32 f = 0u; f < 4u && cur_f != BI_OOM; f = f + 1u) {
    st->br_s[1].num = cur_f; st->br_s[1].den = BI_ONE;
    u64 w = cd_write_kind5_rat(st, 0x70000000u + f, &st->br_s[1], dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos += w; st->u32_scr[15] += 1u;
    cur_f = bi_add(st->bi_pool, cur_f, st->br_neg1.num);
  }
  return pos;
}

u64 cdclt_emit_lrmd_model(CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 24ULL) { return 0ULL; }
  const DagView * d = st->dag; u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 s = 0u; s < st->orig_n_syms; s = s + 1u) {
    SymRec const & sy = d->syms[s];
    if (sym_kind(sy) != SYM_FUN || sym_arity(sy) > 0u) { continue; }
    u32 sk = 3u; st->br_s[0] = st->br_zero;
    if (sy.ret_sort == d->bool_sort) {
      sk = 0u;
      for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
        if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
          u32 v = (t < st->eg->cap_dag_terms) ? st->term_to_var[t] : 0u;
          if (v > 0u && st->assignments[v] > 0) { st->br_s[0] = st->br_one; }
          break;
        }
      }
    } else if (sy.ret_sort == st->int_sort || sy.ret_sort == st->real_sort) {
      sk = (sy.ret_sort == st->int_sort) ? 1u : 2u;
      u32 lv = st->sym_to_lvar[s];
      if (lv != CPC_NONE_ID) {
        if (sundance_lira_get_model_bignum(st->lira_ctx, lv, st->lira_u64_scr) == 0u) {
          return 0ULL;
        }
        st->br_s[0].num = st->lira_u64_scr[0]; st->br_s[0].den = st->lira_u64_scr[1];
      }
    }
    if (sk > 2u || pos >= cap) { return 0ULL; }
    u64 n = sundance_lira_write_rat_entry(st->lira_ctx, s | (sk << 28u), &st->br_s[0],
                                          dst + pos, cap - pos);
    if (n == 0ULL) { return 0ULL; }
    pos += n; n_ent += 1u;
  }
  u64 tot = (pos + 7ULL) & (~7ULL);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cdclt_wr_u32_le(dst, 0ULL, LRMD_MAGIC_U32); cdclt_wr_u32_le(dst, 4ULL, 1u);
  cdclt_wr_u32_le(dst, 8ULL, n_ent); cdclt_wr_u32_le(dst, 12ULL, static_cast<u32>(tot));
  return tot;
}

} // namespace sundance
"

def cdclt_lira_head_fns : List Fn :=
  cdclt_lira_a_fns ++ cdclt_lira_lin_fns

end

public section

theorem cdclt_lira_head_fns_wf : ∀ f ∈ cdclt_lira_head_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact cdclt_lira_a_fns_wf f h
  · exact cdclt_lira_lin_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
