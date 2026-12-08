/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# CPC Verified C0 Kernel Spine: Arena Carve-Up & Pass-1 DAG Validator (`Cpc.Src.Validate`)

Pure zero-exit, zero-extern, acyclic Extended C0 (`<= 6` arguments per function) implementation of
Rulings 1 & 2 (`final_cpc_phased_plan_fable.md`, Phase 1 PR 1.1):
- `cpc_validate_prob(in0_ptr, in0_len) -> {0, 1}`: validates `in0 = PROB ‖ ROM` header, framing,
  8-byte zero-padded alignment, `PROB` closure, topological `SORT`/`SYM`/`NODE` tables (Core, UF,
  Int, BitVec), canonical literals, and `Bool`-sorted `ASSERT`/`LEMMA` arrays in place (`0` writes).
- `cpc_validate_cert(in0_ptr, in0_len, cert_ptr, cert_len) -> {0, 1}`: validates `PROB` + `CERT`
  header, framing, zero-padded alignment, `STEP` framing, and `SORTX`/`SYMX`/`NODEX` extensions in
  place (`0` writes).
- `cpc_carve_work` & `cpc_validate_steps` & `cpc_validate_dag`: carves `work` into `CpcState`
  (`128` B) + `fact[n_steps]` + `scope[max_depth]` + `mark[total_nodes]` + `scratch`, checks
  `CERT.STEP` control/scope/causality/Bool-conclusion well-formedness (`DagView.Wf`), and leaves
  `work` initialized (`fact = NONE`, `mark = 0`, `cur_depth = 0`) for Pass-2 `cpc_replay`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src

public section

run_cmd elabProjectC0 (postlude := true) `cpc_validate "
#include \"cpc_internal.h\"

u32 cpc_rd_u8(u64 base, u64 byte_off) {
  return (u32)((const u8 *)base)[byte_off];
}

u32 cpc_rd_u32(u64 base, u64 word_idx) {
  return ((const u32 *)base)[word_idx];
}

u64 cpc_rd_u64(u64 base, u64 qword_idx) {
  return ((const u64 *)base)[qword_idx];
}

void cpc_clear_facts(u64 fact_base, u32 lo, u32 hi) {
  u32 *arr = (u32 *)fact_base;
  u32 i = lo;
  while (i < hi) {
    arr[i] = CPC_NONE_ID;
    i = i + 1u;
  }
}

void cpc_zero_u32(u64 arr_base, u32 count) {
  u32 *arr = (u32 *)arr_base;
  u32 i = 0u;
  while (i < count) {
    arr[i] = 0u;
    i = i + 1u;
  }
}

u64 cpc_check_zero_bytes(u64 base, u64 lo, u64 hi) {
  u64 k = lo;
  while (k < hi) {
    if (cpc_rd_u8(base, k) != 0u) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 cpc_prob_hdr_ok(u64 in0_ptr, u64 in0_len) {
  if (in0_len < CPC_PROB_HDR_BYTES || in0_len > 0xFFFFFFFFFFFFFFFFULL - in0_ptr) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (ph->magic != CPC_PROB_MAGIC || ph->version != CPC_FORMAT_VERSION) {
    return 0ULL;
  }
  if (ph->n_dt != 0u) {
    return 0ULL;
  }
  if (ph->reserved0 != 0u || ph->reserved1 != 0u ||
      ph->reserved2 != 0u || ph->reserved3 != 0u) {
    return 0ULL;
  }
  if (ph->n_sorts >= CPC_NONE_ID || ph->n_syms >= CPC_NONE_ID ||
      ph->n_nodes >= CPC_NONE_ID) {
    return 0ULL;
  }
  u64 sort_off = CPC_PROB_HDR_BYTES;
  u64 sym_off = sort_off + ((u64)ph->n_sorts << 4ULL);
  u64 node_off = sym_off + ((u64)ph->n_syms << 4ULL);
  u64 pool_off = node_off + ((u64)ph->n_nodes << 4ULL);
  u64 lit_off = (pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  u64 total_off = (lemma_off + ((u64)ph->n_lemmas << 2ULL) + 7ULL) & ~7ULL;
  if (total_off != (u64)ph->prob_bytes) {
    return 0ULL;
  }
  if (total_off + (u64)ph->rom_bytes != in0_len) {
    return 0ULL;
  }
  if ((ph->n_pool & 1u) != 0u) {
    if (cpc_rd_u32(in0_ptr + pool_off, (u64)ph->n_pool) != 0u) {
      return 0ULL;
    }
  }
  if ((ph->n_asserts & 1u) != 0u) {
    if (cpc_rd_u32(in0_ptr + assert_off, (u64)ph->n_asserts) != 0u) {
      return 0ULL;
    }
  }
  if ((ph->n_lemmas & 1u) != 0u) {
    if (cpc_rd_u32(in0_ptr + lemma_off, (u64)ph->n_lemmas) != 0u) {
      return 0ULL;
    }
  }
  return 1ULL;
}

u64 cpc_check_step_framing(u64 step_base, u32 n_steps, u32 step_words) {
  u64 pos = 0ULL;
  u32 s = 0u;
  while (s < n_steps) {
    if (pos + 4ULL > (u64)step_words) {
      return 0ULL;
    }
    const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
    if ((sh->opc_flags & 0xFFFFu) == 0u) {
      return 0ULL;
    }
    u64 next_pos = pos + 4ULL + (u64)sh->n_prem + (u64)sh->n_arg;
    if (next_pos > (u64)step_words) {
      return 0ULL;
    }
    pos = next_pos;
    s = s + 1u;
  }
  return (pos == (u64)step_words) ? 1ULL : 0ULL;
}

u64 cpc_cert_hdr_ok(u64 cert_ptr, u64 cert_len) {
  if (cert_len < CPC_CERT_HDR_BYTES || cert_len > 0xFFFFFFFFFFFFFFFFULL - cert_ptr) {
    return 0ULL;
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  if (ch->magic != CPC_CERT_MAGIC || ch->version != CPC_FORMAT_VERSION) {
    return 0ULL;
  }
  if ((ch->scratch_bytes & 7u) != 0u) {
    return 0ULL;
  }
  if (ch->reserved0 != 0u || ch->reserved1 != 0u ||
      ch->reserved2 != 0u || ch->reserved3 != 0u) {
    return 0ULL;
  }
  if (ch->n_steps >= CPC_NONE_ID) {
    return 0ULL;
  }
  u64 sort_x_off = CPC_CERT_HDR_BYTES;
  u64 sym_x_off = sort_x_off + ((u64)ch->n_sorts_x << 4ULL);
  u64 node_x_off = sym_x_off + ((u64)ch->n_syms_x << 4ULL);
  u64 pool_x_off = node_x_off + ((u64)ch->n_nodes_x << 4ULL);
  u64 lit_x_off = (pool_x_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  u64 step_off = lit_x_off + ((u64)ch->n_lit_x << 3ULL);
  u64 aux_off = (step_off + ((u64)ch->step_words << 2ULL) + 7ULL) & ~7ULL;
  u64 total_off = (aux_off + (u64)ch->aux_bytes + 7ULL) & ~7ULL;
  if (total_off != cert_len) {
    return 0ULL;
  }
  if ((ch->n_pool_x & 1u) != 0u) {
    if (cpc_rd_u32(cert_ptr + pool_x_off, (u64)ch->n_pool_x) != 0u) {
      return 0ULL;
    }
  }
  if ((ch->step_words & 1u) != 0u) {
    if (cpc_rd_u32(cert_ptr + step_off, (u64)ch->step_words) != 0u) {
      return 0ULL;
    }
  }
  if (cpc_check_zero_bytes(cert_ptr, aux_off + (u64)ch->aux_bytes, total_off) == 0ULL) {
    return 0ULL;
  }
  return cpc_check_step_framing(cert_ptr + step_off, ch->n_steps, ch->step_words);
}

u64 cpc_check_one_sort(u64 sort_base, u32 idx, u32 base_id) {
  const CpcSortRec *sr = (const CpcSortRec *)(sort_base + ((u64)idx << 4ULL));
  if (sr->self_id != base_id + idx || sr->b != 0u) {
    return 0ULL;
  }
  u32 kind = sr->kind;
  u32 a = sr->a;
  if (kind == CPC_SORT_BOOL || kind == CPC_SORT_INT) {
    return (a == 0u) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SORT_BV) {
    return (a >= 1u && a < CPC_MAX_BV_WIDTH) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SORT_USORT) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_sort_table(u64 sort_base, u32 count, u32 base_id) {
  u32 i = 0u;
  while (i < count) {
    if (cpc_check_one_sort(sort_base, i, base_id) == 0ULL) {
      return 0ULL;
    }
    i = i + 1u;
  }
  return 1ULL;
}

u64 cpc_sort_pack(u64 in0_ptr, u64 cert_ptr, u32 n_sorts, u32 sid) {
  u64 addr = (sid < n_sorts)
    ? (in0_ptr + CPC_PROB_HDR_BYTES + ((u64)sid << 4ULL))
    : (cert_ptr + CPC_CERT_HDR_BYTES + ((u64)(sid - n_sorts) << 4ULL));
  const CpcSortRec *sr = (const CpcSortRec *)addr;
  return ((u64)sr->kind << 32ULL) | (u64)sr->a;
}

u64 cpc_check_pool_lt(u64 pool_base, u32 off, u32 count, u32 bound) {
  u32 j = 0u;
  while (j < count) {
    if (cpc_rd_u32(pool_base, (u64)off + (u64)j) >= bound) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_check_one_sym(u64 sym_base, u32 idx, u32 base_id,
                      u32 sort_bound, u64 pool_base, u32 n_pool) {
  const CpcSymRec *yr = (const CpcSymRec *)(sym_base + ((u64)idx << 4ULL));
  if (yr->self_id != base_id + idx) {
    return 0ULL;
  }
  if ((yr->kind_arity & 0xFFu) != CPC_SYM_FUN) {
    return 0ULL;
  }
  u32 arity = yr->kind_arity >> 8u;
  if (yr->ret_sort >= sort_bound) {
    return 0ULL;
  }
  if ((u64)yr->arg_pool_off + (u64)arity > (u64)n_pool) {
    return 0ULL;
  }
  return cpc_check_pool_lt(pool_base, yr->arg_pool_off, arity, sort_bound);
}

u64 cpc_check_sym_table(u64 sym_base, u32 count, u32 base_id,
                        u32 sort_bound, u64 pool_base, u32 n_pool) {
  u32 i = 0u;
  while (i < count) {
    if (cpc_check_one_sym(sym_base, i, base_id, sort_bound, pool_base, n_pool) == 0ULL) {
      return 0ULL;
    }
    i = i + 1u;
  }
  return 1ULL;
}

u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (nid < ph->n_nodes) {
    return in0_ptr + CPC_PROB_HDR_BYTES +
      (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)nid) << 4ULL);
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  return cert_ptr + CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)(nid - ph->n_nodes)) << 4ULL);
}

u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nid);
  return cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, nr->sort_id);
}

u64 cpc_node_nat_lit(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nid);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar != CPC_AR_LITERAL || op != CPC_OP_INT_POS) {
    return CPC_BAD_NAT;
  }
  if (nr->a1 == 0u) {
    return 0ULL;
  }
  if (nr->a1 > 1u) {
    return CPC_BIG_NAT;
  }
  u64 lit_base = 0ULL;
  if (nid < ph->n_nodes) {
    u64 p_pool_off = CPC_PROB_HDR_BYTES +
      (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
    u64 p_lit_off = (p_pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
    lit_base = in0_ptr + p_lit_off;
  } else {
    const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
    u64 c_pool_off = CPC_CERT_HDR_BYTES +
      (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
    u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
    lit_base = cert_ptr + c_lit_off;
  }
  u64 v = cpc_rd_u64(lit_base, (u64)nr->a0);
  return (v >= CPC_BIG_NAT) ? CPC_BIG_NAT : v;
}

u64 cpc_local_pool_base(u64 in0_ptr, u64 cert_ptr, u32 is_cert) {
  if (is_cert == 0u) {
    const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
    return in0_ptr + CPC_PROB_HDR_BYTES +
      (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  return cert_ptr + CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
}

u32 cpc_op_child_at(u64 pool_base, u32 ar, u32 a0, u32 a1, u32 j) {
  if (ar == CPC_AR_INLINE1) {
    return a0;
  }
  if (ar == CPC_AR_INLINE2) {
    return (j == 0u) ? a0 : a1;
  }
  return cpc_rd_u32(pool_base, (u64)a0 + (u64)j);
}

u64 cpc_check_node_lit(u64 lit_base, u32 n_lit, u32 op, u64 decl_sp, u32 a0, u32 a1) {
  if ((u64)a0 + (u64)a1 > (u64)n_lit) {
    return 0ULL;
  }
  if (op == CPC_OP_INT_POS) {
    if (decl_sp != CPC_SPACK_INT) {
      return 0ULL;
    }
    if (a1 == 0u) {
      return 1ULL;
    }
    return (cpc_rd_u64(lit_base, (u64)a0 + (u64)a1 - 1ULL) != 0ULL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_INT_NEG) {
    if (decl_sp != CPC_SPACK_INT || a1 == 0u) {
      return 0ULL;
    }
    return (cpc_rd_u64(lit_base, (u64)a0 + (u64)a1 - 1ULL) != 0ULL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_LIT) {
    if ((decl_sp >> 32ULL) != CPC_SPACK_BV_TAG) {
      return 0ULL;
    }
    u32 w = (u32)decl_sp;
    u64 want = ((u64)w + 63ULL) >> 6ULL;
    if ((u64)a1 != want) {
      return 0ULL;
    }
    u32 rem = w & 63u;
    if (rem == 0u) {
      return 1ULL;
    }
    u64 top = cpc_rd_u64(lit_base, (u64)a0 + (u64)a1 - 1ULL);
    return ((top >> (u64)rem) == 0ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_sym_app_args(u64 in0_ptr, u64 cert_ptr,
                           u64 node_args_addr, u64 sym_args_addr, u32 arg_cnt) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u32 j = 0u;
  while (j < arg_cnt) {
    u32 cid = cpc_rd_u32(node_args_addr, (u64)j);
    u32 dom_sid = cpc_rd_u32(sym_args_addr, (u64)j);
    if (cpc_node_spack(in0_ptr, cert_ptr, cid) !=
        cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, dom_sid)) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_check_node_sym(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 self_id) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  u64 decl_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, nr->sort_id);
  u32 sym_bound = ph->n_syms;
  u32 local_n_pool = ph->n_pool;
  if (is_cert != 0u) {
    const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
    sym_bound = ph->n_syms + ch->n_syms_x;
    local_n_pool = ch->n_pool_x;
  }
  if (ar == CPC_AR_SYM_REF) {
    if (op != CPC_OP_SYM_REF || nr->a1 != 0u || nr->a0 >= sym_bound) {
      return 0ULL;
    }
    u64 sym_addr = (nr->a0 < ph->n_syms)
      ? (in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)nr->a0) << 4ULL))
      : (cert_ptr + CPC_CERT_HDR_BYTES +
          (((u64)((const CpcCertHdr *)cert_ptr)->n_sorts_x +
            (u64)(nr->a0 - ph->n_syms)) << 4ULL));
    const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
    if ((yr->kind_arity >> 8u) != 0u) {
      return 0ULL;
    }
    return (cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort) == decl_sp)
      ? 1ULL : 0ULL;
  }
  u64 node_pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (op != CPC_OP_SYM_APP || nr->a1 < 2u ||
      (u64)nr->a0 + (u64)nr->a1 > (u64)local_n_pool) {
    return 0ULL;
  }
  u32 sym_id = cpc_rd_u32(node_pool_base, (u64)nr->a0);
  if (sym_id >= sym_bound) {
    return 0ULL;
  }
  u64 sym_addr = 0ULL;
  u64 sym_pool_base = 0ULL;
  if (sym_id < ph->n_syms) {
    sym_addr = in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)sym_id) << 4ULL);
    sym_pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, 0u);
  } else {
    const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
    sym_addr = cert_ptr + CPC_CERT_HDR_BYTES +
      (((u64)ch->n_sorts_x + (u64)(sym_id - ph->n_syms)) << 4ULL);
    sym_pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, 1u);
  }
  const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
  u32 arg_cnt = nr->a1 - 1u;
  if ((yr->kind_arity >> 8u) != arg_cnt) {
    return 0ULL;
  }
  if (cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort) != decl_sp) {
    return 0ULL;
  }
  if (cpc_check_pool_lt(node_pool_base, nr->a0 + 1u, arg_cnt, self_id) == 0ULL) {
    return 0ULL;
  }
  return cpc_check_sym_app_args(
    in0_ptr, cert_ptr,
    node_pool_base + (((u64)nr->a0 + 1ULL) << 2ULL),
    sym_pool_base + ((u64)yr->arg_pool_off << 2ULL),
    arg_cnt);
}

u64 cpc_all_children_spack(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                           u32 self_id, u64 want_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  u32 j = 0u;
  while (j < cnt) {
    u32 cid = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, j);
    if (cpc_node_spack(in0_ptr, cert_ptr, cid) != want_sp) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_sum_bv_children(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 self_id) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  if (cnt < 2u) {
    return 0ULL;
  }
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  u64 acc = 0ULL;
  u32 j = 0u;
  while (j < cnt) {
    u32 cid = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, j);
    u64 sp = cpc_node_spack(in0_ptr, cert_ptr, cid);
    if ((sp >> 32ULL) != CPC_SPACK_BV_TAG) {
      return 0ULL;
    }
    acc = acc + (u64)(u32)sp;
    if (acc >= (u64)CPC_MAX_BV_WIDTH) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return acc;
}

u64 cpc_check_op_core(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                      u32 self_id, u32 op, u64 decl_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (op == CPC_OP_BOOL_TRUE || op == CPC_OP_BOOL_FALSE) {
    return (cnt == 0u && decl_sp == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_NOT) {
    if (cnt != 1u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_AND || op == CPC_OP_OR || op == CPC_OP_XOR) {
    if (cnt < 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return cpc_all_children_spack(in0_ptr, cert_ptr, is_cert, self_id, CPC_SPACK_BOOL);
  }
  if (op == CPC_OP_IMPLIES) {
    if (cnt != 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_BOOL &&
            cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == CPC_SPACK_BOOL)
      ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_EQ || op == CPC_OP_DISTINCT) {
    if (cnt < 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    u32 c0 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 0u);
    u64 sp0 = cpc_node_spack(in0_ptr, cert_ptr, c0);
    return cpc_all_children_spack(in0_ptr, cert_ptr, is_cert, self_id, sp0);
  }
  if (op == CPC_OP_ITE) {
    if (cnt != 3u) {
      return 0ULL;
    }
    u32 c0 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 0u);
    u32 c1 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 1u);
    u32 c2 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 2u);
    u64 sp1 = cpc_node_spack(in0_ptr, cert_ptr, c1);
    return (cpc_node_spack(in0_ptr, cert_ptr, c0) == CPC_SPACK_BOOL &&
            cpc_node_spack(in0_ptr, cert_ptr, c2) == sp1 &&
            decl_sp == sp1)
      ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_PURIFY) {
    if (cnt != 1u) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == decl_sp) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_op_int(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                     u32 self_id, u32 op, u64 decl_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  if (op == CPC_OP_INT_NEG_OP || op == CPC_OP_INT_ABS ||
      op == CPC_OP_INT_POW2 || op == CPC_OP_INT_LOG2 ||
      op == CPC_OP_INT_DIV_ZERO || op == CPC_OP_MOD_BY_ZERO) {
    if (cnt != 1u || decl_sp != CPC_SPACK_INT) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_INT) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_INT_IS_POW2) {
    if (cnt != 1u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_INT) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_INT_ADD || op == CPC_OP_INT_MUL) {
    if (cnt < 2u || decl_sp != CPC_SPACK_INT) {
      return 0ULL;
    }
    return cpc_all_children_spack(in0_ptr, cert_ptr, is_cert, self_id, CPC_SPACK_INT);
  }
  if (op >= CPC_OP_INT_SUB && op <= CPC_OP_INT_MOD_TOTAL) {
    if (cnt != 2u || decl_sp != CPC_SPACK_INT) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_INT &&
            cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == CPC_SPACK_INT)
      ? 1ULL : 0ULL;
  }
  if (op >= CPC_OP_INT_LE && op <= CPC_OP_INT_GT) {
    if (cnt != 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_INT &&
            cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == CPC_SPACK_INT)
      ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_op_bv_simple(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                           u32 self_id, u32 op, u64 decl_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (cnt == 0u) {
    return 0ULL;
  }
  u32 c0 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 0u);
  u64 sp0 = cpc_node_spack(in0_ptr, cert_ptr, c0);
  if ((sp0 >> 32ULL) != CPC_SPACK_BV_TAG) {
    return 0ULL;
  }
  if (op == CPC_OP_BV_NOT || op == CPC_OP_BV_NEG) {
    return (cnt == 1u && decl_sp == sp0) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_NEGO) {
    return (cnt == 1u && decl_sp == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_UBV_TO_INT || op == CPC_OP_SBV_TO_INT || op == CPC_OP_BV_SIZE) {
    return (cnt == 1u && decl_sp == CPC_SPACK_INT) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_AND || op == CPC_OP_BV_OR || op == CPC_OP_BV_XOR ||
      op == CPC_OP_BV_ADD || op == CPC_OP_BV_MUL) {
    if (cnt < 2u || decl_sp != sp0) {
      return 0ULL;
    }
    return cpc_all_children_spack(in0_ptr, cert_ptr, is_cert, self_id, sp0);
  }
  if ((op >= CPC_OP_BV_NAND && op <= CPC_OP_BV_XNOR) ||
      op == CPC_OP_BV_SUB ||
      (op >= CPC_OP_BV_UDIV && op <= CPC_OP_BV_ASHR)) {
    if (cnt != 2u || decl_sp != sp0) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == sp0) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_COMP) {
    u64 bv1_sp = (CPC_SPACK_BV_TAG << 32ULL) | 1ULL;
    if (cnt != 2u || decl_sp != bv1_sp) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == sp0) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_CONCAT) {
    u64 tw = cpc_sum_bv_children(in0_ptr, cert_ptr, is_cert, self_id);
    if (tw == 0ULL) {
      return 0ULL;
    }
    return (decl_sp == ((CPC_SPACK_BV_TAG << 32ULL) | tw)) ? 1ULL : 0ULL;
  }
  if (op >= CPC_OP_BV_ULT && op <= CPC_OP_BV_SDIVO) {
    if (cnt != 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == sp0) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_op_bv_idx(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                        u32 self_id, u32 op, u64 decl_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (op == CPC_OP_BV_EXTRACT) {
    if (cnt != 3u) {
      return 0ULL;
    }
    u32 c_hi = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 0u);
    u32 c_lo = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 1u);
    u32 c_bv = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 2u);
    u64 sp_bv = cpc_node_spack(in0_ptr, cert_ptr, c_bv);
    if (cpc_node_spack(in0_ptr, cert_ptr, c_hi) != CPC_SPACK_INT ||
        cpc_node_spack(in0_ptr, cert_ptr, c_lo) != CPC_SPACK_INT ||
        (sp_bv >> 32ULL) != CPC_SPACK_BV_TAG) {
      return 0ULL;
    }
    u64 hi = cpc_node_nat_lit(in0_ptr, cert_ptr, c_hi);
    u64 lo = cpc_node_nat_lit(in0_ptr, cert_ptr, c_lo);
    u64 w = (u64)(u32)sp_bv;
    if (hi >= w || lo > hi) {
      return 0ULL;
    }
    u64 out_w = hi - lo + 1ULL;
    return (decl_sp == ((CPC_SPACK_BV_TAG << 32ULL) | out_w)) ? 1ULL : 0ULL;
  }
  if (cnt != 2u) {
    return 0ULL;
  }
  if (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) != CPC_SPACK_INT) {
    return 0ULL;
  }
  u64 k = cpc_node_nat_lit(in0_ptr, cert_ptr, nr->a0);
  u64 sp1 = cpc_node_spack(in0_ptr, cert_ptr, nr->a1);
  if (op == CPC_OP_INT_TO_BV) {
    if (sp1 != CPC_SPACK_INT || k < 1ULL || k >= (u64)CPC_MAX_BV_WIDTH) {
      return 0ULL;
    }
    return (decl_sp == ((CPC_SPACK_BV_TAG << 32ULL) | k)) ? 1ULL : 0ULL;
  }
  if ((sp1 >> 32ULL) != CPC_SPACK_BV_TAG) {
    return 0ULL;
  }
  u64 w = (u64)(u32)sp1;
  if (op == CPC_OP_BV_ZERO_EXT || op == CPC_OP_BV_SIGN_EXT) {
    if (k >= (u64)CPC_MAX_BV_WIDTH || w + k >= (u64)CPC_MAX_BV_WIDTH) {
      return 0ULL;
    }
    return (decl_sp == ((CPC_SPACK_BV_TAG << 32ULL) | (w + k))) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_REPEAT) {
    if (k < 1ULL || k >= (u64)CPC_MAX_BV_WIDTH || w * k >= (u64)CPC_MAX_BV_WIDTH) {
      return 0ULL;
    }
    return (decl_sp == ((CPC_SPACK_BV_TAG << 32ULL) | (w * k))) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_BV_ROT_LEFT || op == CPC_OP_BV_ROT_RIGHT) {
    return (k != CPC_BAD_NAT && decl_sp == sp1) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_one_node(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 self_id) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 sort_bound = ph->n_sorts;
  u32 local_n_pool = ph->n_pool;
  u32 local_n_lit = ph->n_lit;
  if (is_cert != 0u) {
    const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
    sort_bound = ph->n_sorts + ch->n_sorts_x;
    local_n_pool = ch->n_pool_x;
    local_n_lit = ch->n_lit_x;
  }
  if (nr->sort_id >= sort_bound) {
    return 0ULL;
  }
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar > CPC_AR_SYM_APP) {
    return 0ULL;
  }
  if (ar == CPC_AR_SYM_REF || ar == CPC_AR_SYM_APP) {
    return cpc_check_node_sym(in0_ptr, cert_ptr, is_cert, self_id);
  }
  u64 decl_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, nr->sort_id);
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (ar == CPC_AR_LITERAL) {
    u64 buf_ptr = (is_cert == 0u) ? in0_ptr : cert_ptr;
    u64 pool_off = pool_base - buf_ptr;
    u64 lit_off = (pool_off + ((u64)local_n_pool << 2ULL) + 7ULL) & ~7ULL;
    return cpc_check_node_lit(buf_ptr + lit_off, local_n_lit, op, decl_sp, nr->a0, nr->a1);
  }
  if (ar == CPC_AR_INLINE0) {
    if (nr->a0 != 0u || nr->a1 != 0u) {
      return 0ULL;
    }
  } else if (ar == CPC_AR_INLINE1) {
    if (nr->a0 >= self_id || nr->a1 != 0u) {
      return 0ULL;
    }
  } else if (ar == CPC_AR_INLINE2) {
    if (nr->a0 >= self_id || nr->a1 >= self_id) {
      return 0ULL;
    }
  } else {
    if (nr->a1 < 3u || (u64)nr->a0 + (u64)nr->a1 > (u64)local_n_pool) {
      return 0ULL;
    }
    if (cpc_check_pool_lt(pool_base, nr->a0, nr->a1, self_id) == 0ULL) {
      return 0ULL;
    }
  }
  if (op <= CPC_OP_ITE || op == CPC_OP_PURIFY) {
    return cpc_check_op_core(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if ((op >= CPC_OP_INT_NEG_OP && op <= CPC_OP_INT_IS_POW2) ||
      op == CPC_OP_INT_DIV_ZERO || op == CPC_OP_MOD_BY_ZERO) {
    return cpc_check_op_int(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if ((op >= CPC_OP_BV_EXTRACT && op <= CPC_OP_BV_ROT_RIGHT) || op == CPC_OP_INT_TO_BV) {
    return cpc_check_op_bv_idx(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if (op >= CPC_OP_BV_NOT && op <= CPC_OP_BV_SIZE) {
    return cpc_check_op_bv_simple(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  return 0ULL;
}

u64 cpc_check_node_table(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 count) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u32 base_id = (is_cert == 0u) ? 0u : ph->n_nodes;
  u32 k = 0u;
  while (k < count) {
    if (cpc_check_one_node(in0_ptr, cert_ptr, is_cert, base_id + k) == 0ULL) {
      return 0ULL;
    }
    k = k + 1u;
  }
  return 1ULL;
}

u64 cpc_check_bool_ids(u64 in0_ptr, u64 ids_base, u32 count, u32 n_nodes) {
  u32 k = 0u;
  while (k < count) {
    u32 tid = cpc_rd_u32(ids_base, (u64)k);
    if (tid >= n_nodes) {
      return 0ULL;
    }
    if (cpc_node_spack(in0_ptr, in0_ptr, tid) != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    k = k + 1u;
  }
  return 1ULL;
}

u64 cpc_validate_prob(u64 in0_ptr, u64 in0_len) {
  if (cpc_prob_hdr_ok(in0_ptr, in0_len) == 0ULL) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 sort_off = CPC_PROB_HDR_BYTES;
  u64 sym_off = sort_off + ((u64)ph->n_sorts << 4ULL);
  u64 node_off = sym_off + ((u64)ph->n_syms << 4ULL);
  u64 pool_off = node_off + ((u64)ph->n_nodes << 4ULL);
  u64 lit_off = (pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  if (cpc_check_sort_table(in0_ptr + sort_off, ph->n_sorts, 0u) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_sym_table(in0_ptr + sym_off, ph->n_syms, 0u, ph->n_sorts,
                          in0_ptr + pool_off, ph->n_pool) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_node_table(in0_ptr, in0_ptr, 0u, ph->n_nodes) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_bool_ids(in0_ptr, in0_ptr + assert_off, ph->n_asserts, ph->n_nodes) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_bool_ids(in0_ptr, in0_ptr + lemma_off, ph->n_lemmas, ph->n_nodes) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

u64 cpc_validate_cert_core(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len) {
  if (cpc_cert_hdr_ok(cert_ptr, cert_len) == 0ULL) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  if ((u64)ph->n_sorts + (u64)ch->n_sorts_x >= (u64)CPC_NONE_ID ||
      (u64)ph->n_syms + (u64)ch->n_syms_x >= (u64)CPC_NONE_ID ||
      (u64)ph->n_nodes + (u64)ch->n_nodes_x >= (u64)CPC_NONE_ID) {
    return 0ULL;
  }
  u32 total_sorts = ph->n_sorts + ch->n_sorts_x;
  u64 sort_x_base = cert_ptr + CPC_CERT_HDR_BYTES;
  u64 sym_x_base = sort_x_base + ((u64)ch->n_sorts_x << 4ULL);
  u64 node_x_base = sym_x_base + ((u64)ch->n_syms_x << 4ULL);
  u64 pool_x_base = node_x_base + ((u64)ch->n_nodes_x << 4ULL);
  if (cpc_check_sort_table(sort_x_base, ch->n_sorts_x, ph->n_sorts) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_sym_table(sym_x_base, ch->n_syms_x, ph->n_syms, total_sorts,
                          pool_x_base, ch->n_pool_x) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_node_table(in0_ptr, cert_ptr, 1u, ch->n_nodes_x) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

u64 cpc_validate_cert(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len) {
  if (cpc_validate_prob(in0_ptr, in0_len) == 0ULL) {
    return 0ULL;
  }
  return cpc_validate_cert_core(in0_ptr, in0_len, cert_ptr, cert_len);
}

u64 cpc_valid_step_opc(u32 opc) {
  if (opc >= 0x0001u && opc <= 0x0004u) { return 1ULL; }
  if (opc >= 0x0010u && opc <= 0x001Au) { return 1ULL; }
  if (opc >= 0x0020u && opc <= 0x003Cu) { return 1ULL; }
  if (opc >= 0x0040u && opc <= 0x0054u) { return 1ULL; }
  if (opc >= 0x0060u && opc <= 0x0064u) { return 1ULL; }
  if (opc >= 0x0070u && opc <= 0x0073u) { return 1ULL; }
  if (opc >= 0x0080u && opc <= 0x0088u) { return 1ULL; }
  if (opc >= 0x0090u && opc <= 0x0099u) { return 1ULL; }
  if (opc >= 0x00A0u && opc <= 0x00ACu) { return 1ULL; }
  if (opc >= 0x00B0u && opc <= 0x00B3u) { return 1ULL; }
  if (opc >= 0x00C0u && opc <= 0x00CEu) { return 1ULL; }
  if (opc >= 0x00D0u && opc <= 0x00D9u) { return 1ULL; }
  if (opc >= 0x00E0u && opc <= 0x00E9u) { return 1ULL; }
  return 0ULL;
}

u64 cpc_is_implies_node(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 lhs, u32 rhs) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 want_op_ar = CPC_OP_IMPLIES | (CPC_AR_INLINE2 << 16u);
  if (nr->op_ar == want_op_ar && nr->a0 == lhs && nr->a1 == rhs) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_step_prems(u64 step_base, u64 pos, u32 n_prem, u32 step_idx, u64 fact_base) {
  const u32 *fact_arr = (const u32 *)fact_base;
  u32 j = 0u;
  while (j < n_prem) {
    u32 pf = cpc_rd_u32(step_base, pos + 4ULL + (u64)j);
    if (pf >= step_idx || fact_arr[pf] == CPC_NONE_ID) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_validate_one_step(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx) {
  CpcState *st = (CpcState *)work_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  if (flags != 0u || cpc_valid_step_opc(opc) == 0ULL) {
    return 0ULL;
  }
  u32 concl = sh->concl;
  u32 n_prem = sh->n_prem;
  u32 n_arg = sh->n_arg;
  if (concl >= st->total_nodes) {
    return 0ULL;
  }
  if (cpc_node_spack(st->in0_ptr, st->cert_ptr, concl) != CPC_SPACK_BOOL) {
    return 0ULL;
  }
  u64 fact_base = work_ptr + st->fact_off;
  u64 scope_base = work_ptr + st->scope_off;
  if (cpc_check_step_prems(step_base, pos, n_prem, step_idx, fact_base) == 0ULL) {
    return 0ULL;
  }
  u32 *fact_arr = (u32 *)fact_base;
  u32 *scope_arr = (u32 *)scope_base;
  const CpcProbHdr *ph = (const CpcProbHdr *)st->in0_ptr;
  u64 p_pool_off = CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  u64 p_lit_off = (p_pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = p_lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  if (opc == CPC_STEP_ASSUME) {
    if (st->cur_depth != 0u || n_prem != 0u || n_arg != 1u) {
      return 0ULL;
    }
    u32 slot = cpc_rd_u32(step_base, pos + 4ULL);
    if (slot >= ph->n_asserts ||
        cpc_rd_u32(st->in0_ptr + assert_off, (u64)slot) != concl) {
      return 0ULL;
    }
    fact_arr[step_idx] = concl;
    return pos + 5ULL;
  }
  if (opc == CPC_STEP_LEMMA) {
    if (n_prem != 0u || n_arg != 1u) {
      return 0ULL;
    }
    u32 slot = cpc_rd_u32(step_base, pos + 4ULL);
    if (slot >= ph->n_lemmas ||
        cpc_rd_u32(st->in0_ptr + lemma_off, (u64)slot) != concl) {
      return 0ULL;
    }
    fact_arr[step_idx] = concl;
    return pos + 5ULL;
  }
  if (opc == CPC_STEP_PUSH) {
    if (n_prem != 0u || n_arg != 0u || st->cur_depth >= st->max_depth) {
      return 0ULL;
    }
    u32 d = st->cur_depth;
    scope_arr[(u64)d << 1ULL] = concl;
    scope_arr[((u64)d << 1ULL) + 1ULL] = step_idx;
    st->cur_depth = d + 1u;
    fact_arr[step_idx] = concl;
    return pos + 4ULL;
  }
  if (opc == CPC_STEP_POP) {
    if (st->cur_depth == 0u || n_prem != 1u || n_arg != 0u) {
      return 0ULL;
    }
    u32 top_d = st->cur_depth - 1u;
    u32 asm_tid = scope_arr[(u64)top_d << 1ULL];
    u32 push_idx = scope_arr[((u64)top_d << 1ULL) + 1ULL];
    u32 prem0 = cpc_rd_u32(step_base, pos + 4ULL);
    u32 body_tid = fact_arr[prem0];
    if (cpc_is_implies_node(st->in0_ptr, st->cert_ptr, concl, asm_tid, body_tid) == 0ULL) {
      return 0ULL;
    }
    cpc_clear_facts(fact_base, push_idx, step_idx);
    fact_arr[step_idx] = concl;
    st->cur_depth = top_d;
    return pos + 5ULL;
  }
  fact_arr[step_idx] = concl;
  return pos + 4ULL + (u64)n_prem + (u64)n_arg;
}

u64 cpc_carve_work(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                   u64 work_ptr, u64 work_len) {
  if (work_len > 0xFFFFFFFFFFFFFFFFULL - work_ptr) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u32 total_sorts = ph->n_sorts + ch->n_sorts_x;
  u32 total_syms = ph->n_syms + ch->n_syms_x;
  u32 total_nodes = ph->n_nodes + ch->n_nodes_x;
  u64 fact_off = CPC_STATE_BYTES;
  u64 scope_off = (fact_off + ((u64)ch->n_steps << 2ULL) + 7ULL) & ~7ULL;
  u64 mark_off = (scope_off + ((u64)ch->max_depth << 3ULL) + 7ULL) & ~7ULL;
  u64 scratch_off = (mark_off + ((u64)total_nodes << 2ULL) + 7ULL) & ~7ULL;
  u64 total_work = (scratch_off + (u64)ch->scratch_bytes + 7ULL) & ~7ULL;
  if (work_len < total_work) {
    return 0ULL;
  }
  CpcState *st = (CpcState *)work_ptr;
  st->in0_ptr = in0_ptr;
  st->in0_len = in0_len;
  st->cert_ptr = cert_ptr;
  st->cert_len = cert_len;
  st->work_ptr = work_ptr;
  st->work_len = work_len;
  st->fact_off = fact_off;
  st->scope_off = scope_off;
  st->mark_off = mark_off;
  st->scratch_off = scratch_off;
  st->scratch_top = scratch_off;
  st->n_sorts = ph->n_sorts;
  st->n_syms = ph->n_syms;
  st->n_nodes = ph->n_nodes;
  st->total_sorts = total_sorts;
  st->total_syms = total_syms;
  st->total_nodes = total_nodes;
  st->n_steps = ch->n_steps;
  st->max_depth = ch->max_depth;
  st->cur_depth = 0u;
  st->mark_epoch = 0u;
  cpc_clear_facts(work_ptr + fact_off, 0u, ch->n_steps);
  cpc_zero_u32(work_ptr + mark_off, total_nodes);
  return 1ULL;
}

u64 cpc_validate_steps(u64 work_ptr) {
  CpcState *st = (CpcState *)work_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)st->cert_ptr;
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  u64 step_base = st->cert_ptr + c_lit_off + ((u64)ch->n_lit_x << 3ULL);
  u64 pos = 0ULL;
  u32 step_idx = 0u;
  while (step_idx < st->n_steps) {
    pos = cpc_validate_one_step(work_ptr, step_base, pos, step_idx);
    if (pos == 0ULL) {
      return 0ULL;
    }
    step_idx = step_idx + 1u;
  }
  if (st->cur_depth != 0u) {
    return 0ULL;
  }
  cpc_clear_facts(work_ptr + st->fact_off, 0u, st->n_steps);
  return 1ULL;
}

u64 cpc_validate_dag(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                     u64 work_ptr, u64 work_len) {
  if (cpc_validate_prob(in0_ptr, in0_len) == 0ULL) {
    return 0ULL;
  }
  if (cpc_validate_cert_core(in0_ptr, in0_len, cert_ptr, cert_len) == 0ULL) {
    return 0ULL;
  }
  if (cpc_carve_work(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  if (cpc_validate_steps(work_ptr) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}
"

/-- Closed acyclic `LeanQbe.T.Module` for the CPC Pass-1 validator & arena carve-up. -/
@[expose] def cpcValidateMod : LeanQbe.T.Module :=
  { fns := cpc_validate_fns, externs := [], exits := [] }

theorem cpcValidateMod_fns : cpcValidateMod.fns = cpc_validate_fns := rfl

theorem cpcValidateMod_externs : cpcValidateMod.externs = [] := rfl

theorem cpcValidateMod_exits : cpcValidateMod.exits = [] := rfl

theorem cpcValidateMod_checkAcyclic : cpcValidateMod.checkAcyclic = true := by
  c0_kernel_rfl

theorem cpcValidateMod_wf : ∀ f ∈ cpcValidateMod.fns, f.Wf :=
  fns_wf

end

#guard cpcValidateMod.fns.length == 42
#guard (cpcValidateMod.fns.map Fn.name).eraseDups.length == 42
#guard cpcValidateMod.checkAcyclic == true
#guard cpcValidateMod.exits.isEmpty
#guard cpcValidateMod.externs.isEmpty
#guard cpcValidateMod.fns.all (fun f => f.as.length <= 6)

end LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
