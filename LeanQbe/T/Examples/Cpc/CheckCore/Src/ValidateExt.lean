/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared Mode-Parameterized Pass-1 Validator (`Cpc.CheckCore.Src.ValidateExt`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function) extension of
`Cpc.CheckCore.Src.Validate` parameterized by `u64 mode_flags`:

- `CPC_MODE_PHASE1 = 0`: delegates directly to `cpc_validate_prob` / `cpc_check_one_node`.
- `CPC_MODE_ALLOW_REAL = 1`: enables `REAL` sort, canonical `realLit` (`0` and reduced `±p/q`
  with `cpc_gcd64(p, q) == 1`), and `Real` operators (`0x0030..0x003D`, `0x0093`).
- `CPC_MODE_ALLOW_DT_QUANT = 2`: enables `PROB.DT` with SMT-LIB 2.6 §4.2.3 constructive
  inhabitation (`cpc_validate_dt`, closing `S4-04`), `.dt`/`.ctorSym`/`.selSym`, strict
  `yr->ret_sort == nr->sort_id` on `.varSym` (`S4-20`), canonical `.inline2` `dtTester`
  (`S4-09`), `dtUpdater`, and `FORALL`/`EXISTS` binders.
- `CPC_MODE_REQUIRE_NO_ROM = 8`: enforces `ph->rom_bytes == 0`.
- `CPC_MODE_SUNDANCE = 7`: unified Sundance profile (`ALLOW_REAL | ALLOW_DT_QUANT | ALLOW_SUB_EXT`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate

public section

run_cmd elabProjectC0 (postlude := true) `cpc_validate_ext "
#include \"cpc_internal.h\"

extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_rd_u64(u64 base, u64 qword_idx);
extern u64 cpc_cert_hdr_ok(u64 cert_ptr, u64 cert_len);
extern u64 cpc_sort_pack(u64 in0_ptr, u64 cert_ptr, u32 n_sorts, u32 sid);
extern u64 cpc_check_pool_lt(u64 pool_base, u32 off, u32 count, u32 bound);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_local_pool_base(u64 in0_ptr, u64 cert_ptr, u32 is_cert);
extern u32 cpc_op_child_at(u64 pool_base, u32 ar, u32 a0, u32 a1, u32 j);
extern u64 cpc_check_node_lit(u64 lit_base, u32 n_lit, u32 op, u64 decl_sp, u32 a0, u32 a1);
extern u64 cpc_check_sym_app_args(u64 in0_ptr, u64 cert_ptr,
                                  u64 node_args_addr, u64 sym_args_addr, u32 arg_cnt);
extern u64 cpc_all_children_spack(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                                  u32 self_id, u64 want_sp);
extern u64 cpc_check_op_core(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                             u32 self_id, u32 op, u64 decl_sp);
extern u64 cpc_check_op_int(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                            u32 self_id, u32 op, u64 decl_sp);
extern u64 cpc_check_op_bv_simple(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                                  u32 self_id, u32 op, u64 decl_sp);
extern u64 cpc_check_op_bv_idx(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                               u32 self_id, u32 op, u64 decl_sp);
extern u64 cpc_check_one_node(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 self_id);
extern u64 cpc_check_bool_ids(u64 in0_ptr, u64 ids_base, u32 count, u32 n_nodes);
extern u64 cpc_validate_prob(u64 in0_ptr, u64 in0_len);
extern u64 cpc_validate_cert_core(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len);
extern u64 cpc_carve_work(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                          u64 work_ptr, u64 work_len);
extern u64 cpc_validate_steps(u64 work_ptr);

u64 cpc_gcd64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 t = a % b;
    a = b;
    b = t;
  }
  return a;
}

u64 cpc_prob_dt_off(u64 in0_ptr) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 pool_off = CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  u64 lit_off = (pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  return (lemma_off + ((u64)ph->n_lemmas << 2ULL) + 7ULL) & ~7ULL;
}

u64 cpc_prob_hdr_ok_mode(u64 in0_ptr, u64 in0_len, u64 mode_flags) {
  if (in0_len < CPC_PROB_HDR_BYTES || in0_len > 0xFFFFFFFFFFFFFFFFULL - in0_ptr) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  if (ph->magic != CPC_PROB_MAGIC || ph->version != CPC_FORMAT_VERSION) {
    return 0ULL;
  }
  if ((mode_flags & CPC_MODE_REQUIRE_NO_ROM) != 0ULL && ph->rom_bytes != 0u) {
    return 0ULL;
  }
  if ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) == 0ULL && ph->n_dt != 0u) {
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
  u64 pool_off = CPC_PROB_HDR_BYTES +
    (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  u64 lit_off = (pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  u64 dt_off = (lemma_off + ((u64)ph->n_lemmas << 2ULL) + 7ULL) & ~7ULL;
  u64 total_off = (dt_off + ((u64)ph->n_dt << 2ULL) + 7ULL) & ~7ULL;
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
  if ((ph->n_dt & 1u) != 0u) {
    if (cpc_rd_u32(in0_ptr + dt_off, (u64)ph->n_dt) != 0u) {
      return 0ULL;
    }
  }
  return 1ULL;
}

u64 cpc_check_one_sort_mode(u64 sort_base, u32 idx, u32 base_id, u64 mode_flags) {
  const CpcSortRec *sr = (const CpcSortRec *)(sort_base + ((u64)idx << 4ULL));
  if (sr->self_id != base_id + idx) {
    return 0ULL;
  }
  u32 kind = sr->kind;
  u32 a = sr->a;
  if (kind == CPC_SORT_ARRAY) {
    return ((mode_flags & CPC_MODE_ALLOW_SUB_EXT) != 0ULL &&
            a < sr->self_id && sr->b < sr->self_id) ? 1ULL : 0ULL;
  }
  if (sr->b != 0u) {
    return 0ULL;
  }
  if (kind == CPC_SORT_BOOL || kind == CPC_SORT_INT) {
    return (a == 0u) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SORT_REAL) {
    return ((mode_flags & CPC_MODE_ALLOW_REAL) != 0ULL && a == 0u) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SORT_BV) {
    return (a >= 1u && a < CPC_MAX_BV_WIDTH) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SORT_USORT) {
    return 1ULL;
  }
  if (kind == CPC_SORT_DT) {
    return ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) != 0ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_sort_table_mode(u64 sort_base, u32 count, u32 base_id, u64 mode_flags) {
  u32 i = 0u;
  while (i < count) {
    if (cpc_check_one_sort_mode(sort_base, i, base_id, mode_flags) == 0ULL) {
      return 0ULL;
    }
    i = i + 1u;
  }
  return 1ULL;
}

u64 cpc_check_sym_kind_mode(u32 kind_arity, u64 mode_flags) {
  u32 kind = kind_arity & 0xFFu;
  u32 arity = kind_arity >> 8u;
  if (kind == CPC_SYM_FUN) {
    return 1ULL;
  }
  if (kind == CPC_SYM_VAR) {
    return (arity == 0u) ? 1ULL : 0ULL;
  }
  if (kind == CPC_SYM_CTOR || kind == CPC_SYM_SEL) {
    return ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) != 0ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_sym_table_mode(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u64 mode_flags) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 sym_base = in0_ptr + CPC_PROB_HDR_BYTES + ((u64)ph->n_sorts << 4ULL);
  u32 count = ph->n_syms;
  u32 base_id = 0u;
  u32 sort_bound = ph->n_sorts;
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  u32 n_pool = ph->n_pool;
  if (is_cert != 0u) {
    const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
    sym_base = cert_ptr + CPC_CERT_HDR_BYTES + ((u64)ch->n_sorts_x << 4ULL);
    count = ch->n_syms_x;
    base_id = ph->n_syms;
    sort_bound = ph->n_sorts + ch->n_sorts_x;
    n_pool = ch->n_pool_x;
  }
  u32 i = 0u;
  while (i < count) {
    const CpcSymRec *yr = (const CpcSymRec *)(sym_base + ((u64)i << 4ULL));
    if (yr->self_id != base_id + i) {
      return 0ULL;
    }
    if (cpc_check_sym_kind_mode(yr->kind_arity, mode_flags) == 0ULL) {
      return 0ULL;
    }
    u32 arity = yr->kind_arity >> 8u;
    if (yr->ret_sort >= sort_bound || (u64)yr->arg_pool_off + (u64)arity > (u64)n_pool) {
      return 0ULL;
    }
    if (cpc_check_pool_lt(pool_base, yr->arg_pool_off, arity, sort_bound) == 0ULL) {
      return 0ULL;
    }
    i = i + 1u;
  }
  return 1ULL;
}

u64 cpc_dt_decl_count(u64 dt_base, u32 n_dt) {
  u64 pos = 0ULL;
  u64 n_decls = 0ULL;
  while (pos < (u64)n_dt) {
    if (pos + 2ULL > (u64)n_dt || n_decls >= (u64)CPC_MAX_DT_DECLS) {
      return CPC_BAD_NAT;
    }
    u32 n_ctors = cpc_rd_u32(dt_base, pos + 1ULL);
    if (n_ctors == 0u) {
      return CPC_BAD_NAT;
    }
    pos = pos + 2ULL;
    u32 c = 0u;
    while (c < n_ctors) {
      if (pos + 2ULL > (u64)n_dt) {
        return CPC_BAD_NAT;
      }
      u32 n_sels = cpc_rd_u32(dt_base, pos + 1ULL);
      if (pos + 2ULL + (u64)n_sels > (u64)n_dt) {
        return CPC_BAD_NAT;
      }
      pos = pos + 2ULL + (u64)n_sels;
      c = c + 1u;
    }
    n_decls = n_decls + 1ULL;
  }
  return n_decls;
}

u64 cpc_dt_find_decl_idx(u64 in0_ptr, u64 dt_base, u32 n_dt, u32 want_dt_id) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 pos = 0ULL;
  u64 d_idx = 0ULL;
  while (pos < (u64)n_dt) {
    u32 sid = cpc_rd_u32(dt_base, pos);
    u32 n_ctors = cpc_rd_u32(dt_base, pos + 1ULL);
    if (sid < ph->n_sorts) {
      u64 sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, sid);
      if ((sp >> 32ULL) == CPC_SPACK_DT_TAG && (u32)sp == want_dt_id) {
        return d_idx;
      }
    }
    pos = pos + 2ULL;
    u32 c = 0u;
    while (c < n_ctors) {
      u32 n_sels = cpc_rd_u32(dt_base, pos + 1ULL);
      pos = pos + 2ULL + (u64)n_sels;
      c = c + 1u;
    }
    d_idx = d_idx + 1ULL;
  }
  return CPC_BAD_NAT;
}

u64 cpc_dt_sym_uses(u64 dt_base, u32 n_dt, u32 want_sym) {
  u64 pos = 0ULL;
  u64 hits = 0ULL;
  while (pos < (u64)n_dt) {
    u32 n_ctors = cpc_rd_u32(dt_base, pos + 1ULL);
    pos = pos + 2ULL;
    u32 c = 0u;
    while (c < n_ctors) {
      u32 ctor_sym = cpc_rd_u32(dt_base, pos);
      u32 n_sels = cpc_rd_u32(dt_base, pos + 1ULL);
      if (ctor_sym == want_sym) {
        hits = hits + 1ULL;
      }
      u32 j = 0u;
      while (j < n_sels) {
        if (cpc_rd_u32(dt_base, pos + 2ULL + (u64)j) == want_sym) {
          hits = hits + 1ULL;
        }
        j = j + 1u;
      }
      pos = pos + 2ULL + (u64)n_sels;
      c = c + 1u;
    }
  }
  return hits;
}

u64 cpc_dt_check_ctor(u64 in0_ptr, u64 dt_base, u32 n_dt, u32 dt_id, u64 cpos) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 sym_base = in0_ptr + CPC_PROB_HDR_BYTES + ((u64)ph->n_sorts << 4ULL);
  u64 pool_base = cpc_local_pool_base(in0_ptr, in0_ptr, 0u);
  u64 dt_sp = (CPC_SPACK_DT_TAG << 32ULL) | (u64)dt_id;
  u32 ctor_sym = cpc_rd_u32(dt_base, cpos);
  u32 n_sels = cpc_rd_u32(dt_base, cpos + 1ULL);
  if (ctor_sym >= ph->n_syms) {
    return 0ULL;
  }
  if (cpc_dt_sym_uses(dt_base, n_dt, ctor_sym) != 1ULL) {
    return 0ULL;
  }
  const CpcSymRec *cyr = (const CpcSymRec *)(sym_base + ((u64)ctor_sym << 4ULL));
  if ((cyr->kind_arity & 0xFFu) != CPC_SYM_CTOR || (cyr->kind_arity >> 8u) != n_sels) {
    return 0ULL;
  }
  if (cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, cyr->ret_sort) != dt_sp) {
    return 0ULL;
  }
  u32 j = 0u;
  while (j < n_sels) {
    u32 sel_sym = cpc_rd_u32(dt_base, cpos + 2ULL + (u64)j);
    if (sel_sym >= ph->n_syms) {
      return 0ULL;
    }
    if (cpc_dt_sym_uses(dt_base, n_dt, sel_sym) != 1ULL) {
      return 0ULL;
    }
    const CpcSymRec *syr = (const CpcSymRec *)(sym_base + ((u64)sel_sym << 4ULL));
    if ((syr->kind_arity & 0xFFu) != CPC_SYM_SEL || (syr->kind_arity >> 8u) != 1u) {
      return 0ULL;
    }
    u32 sel_arg_sid = cpc_rd_u32(pool_base, (u64)syr->arg_pool_off);
    if (cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, sel_arg_sid) != dt_sp) {
      return 0ULL;
    }
    u32 ctor_arg_sid = cpc_rd_u32(pool_base, (u64)cyr->arg_pool_off + (u64)j);
    u64 sel_ret_sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, syr->ret_sort);
    if (sel_ret_sp != cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, ctor_arg_sid)) {
      return 0ULL;
    }
    if ((sel_ret_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && syr->ret_sort != ctor_arg_sid) {
      return 0ULL;
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_dt_ctor_inhab(u64 in0_ptr, u64 dt_base, u32 n_dt, u32 ctor_sym, u64 inhab_mask) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 sym_base = in0_ptr + CPC_PROB_HDR_BYTES + ((u64)ph->n_sorts << 4ULL);
  u64 pool_base = cpc_local_pool_base(in0_ptr, in0_ptr, 0u);
  const CpcSymRec *cyr = (const CpcSymRec *)(sym_base + ((u64)ctor_sym << 4ULL));
  u32 arity = cyr->kind_arity >> 8u;
  u32 j = 0u;
  while (j < arity) {
    u32 arg_sid = cpc_rd_u32(pool_base, (u64)cyr->arg_pool_off + (u64)j);
    u64 sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, arg_sid);
    while ((sp >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
      const CpcSortRec *asr =
        (const CpcSortRec *)(in0_ptr + CPC_PROB_HDR_BYTES + ((u64)arg_sid << 4ULL));
      if (asr->b >= arg_sid) {
        return 0ULL;
      }
      arg_sid = asr->b;
      sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, arg_sid);
    }
    if ((sp >> 32ULL) == CPC_SPACK_DT_TAG) {
      u64 idx = cpc_dt_find_decl_idx(in0_ptr, dt_base, n_dt, (u32)sp);
      if (idx >= (u64)CPC_MAX_DT_DECLS || ((inhab_mask >> idx) & 1ULL) == 0ULL) {
        return 0ULL;
      }
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_validate_dt(u64 in0_ptr) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 dt_base = in0_ptr + cpc_prob_dt_off(in0_ptr);
  u32 n_dt = ph->n_dt;
  u64 n_decls = cpc_dt_decl_count(dt_base, n_dt);
  if (n_decls == CPC_BAD_NAT) {
    return 0ULL;
  }
  u32 s = 0u;
  while (s < ph->n_sorts) {
    u64 sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, s);
    if ((sp >> 32ULL) == CPC_SPACK_DT_TAG) {
      if (cpc_dt_find_decl_idx(in0_ptr, dt_base, n_dt, (u32)sp) == CPC_BAD_NAT) {
        return 0ULL;
      }
    }
    s = s + 1u;
  }
  u64 pos = 0ULL;
  u64 d_idx = 0ULL;
  while (pos < (u64)n_dt) {
    u32 sid = cpc_rd_u32(dt_base, pos);
    u32 n_ctors = cpc_rd_u32(dt_base, pos + 1ULL);
    if (sid >= ph->n_sorts) {
      return 0ULL;
    }
    u64 sp = cpc_sort_pack(in0_ptr, in0_ptr, ph->n_sorts, sid);
    if ((sp >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    u32 dt_id = (u32)sp;
    if (cpc_dt_find_decl_idx(in0_ptr, dt_base, n_dt, dt_id) != d_idx) {
      return 0ULL;
    }
    pos = pos + 2ULL;
    u32 c = 0u;
    while (c < n_ctors) {
      if (cpc_dt_check_ctor(in0_ptr, dt_base, n_dt, dt_id, pos) == 0ULL) {
        return 0ULL;
      }
      u32 n_sels = cpc_rd_u32(dt_base, pos + 1ULL);
      pos = pos + 2ULL + (u64)n_sels;
      c = c + 1u;
    }
    d_idx = d_idx + 1ULL;
  }
  u64 inhab_mask = 0ULL;
  u64 round = 0ULL;
  while (round < n_decls) {
    u64 next_mask = inhab_mask;
    u64 rpos = 0ULL;
    u64 rd = 0ULL;
    while (rpos < (u64)n_dt) {
      u32 n_ctors = cpc_rd_u32(dt_base, rpos + 1ULL);
      rpos = rpos + 2ULL;
      u32 c = 0u;
      while (c < n_ctors) {
        u32 ctor_sym = cpc_rd_u32(dt_base, rpos);
        u32 n_sels = cpc_rd_u32(dt_base, rpos + 1ULL);
        if (((next_mask >> rd) & 1ULL) == 0ULL) {
          if (cpc_dt_ctor_inhab(in0_ptr, dt_base, n_dt, ctor_sym, inhab_mask) != 0ULL) {
            next_mask = next_mask | (1ULL << rd);
          }
        }
        rpos = rpos + 2ULL + (u64)n_sels;
        c = c + 1u;
      }
      rd = rd + 1ULL;
    }
    inhab_mask = next_mask;
    round = round + 1ULL;
  }
  if (n_decls == 0ULL) {
    return 1ULL;
  }
  if (n_decls == 64ULL) {
    return (inhab_mask == 0xFFFFFFFFFFFFFFFFULL) ? 1ULL : 0ULL;
  }
  return (inhab_mask == ((1ULL << n_decls) - 1ULL)) ? 1ULL : 0ULL;
}

u64 cpc_check_real_lit(u64 lit_base, u32 n_lit, u32 a0, u32 a1) {
  if ((u64)a0 + (u64)a1 > (u64)n_lit) {
    return 0ULL;
  }
  if (a1 == 0u) {
    return 1ULL;
  }
  if (a1 < 3u) {
    return 0ULL;
  }
  u64 hdr = cpc_rd_u64(lit_base, (u64)a0);
  u64 np = hdr >> 1ULL;
  if (np == 0ULL || np >= (u64)a1 - 1ULL) {
    return 0ULL;
  }
  u64 nq = (u64)a1 - 1ULL - np;
  u64 p_top = cpc_rd_u64(lit_base, (u64)a0 + np);
  u64 q_top = cpc_rd_u64(lit_base, (u64)a0 + (u64)a1 - 1ULL);
  if (p_top == 0ULL || q_top == 0ULL) {
    return 0ULL;
  }
  if (np == 1ULL && nq == 1ULL) {
    return (cpc_gcd64(p_top, q_top) == 1ULL) ? 1ULL : 0ULL;
  }
  u64 limb_off = 0ULL;
  u64 limb_cnt = 0ULL;
  u64 mod_val = 0ULL;
  if (nq == 1ULL) {
    limb_off = (u64)a0 + 1ULL;
    limb_cnt = np;
    mod_val = q_top;
  } else if (np == 1ULL) {
    limb_off = (u64)a0 + 2ULL;
    limb_cnt = nq;
    mod_val = p_top;
  } else {
    return 0ULL;
  }
  if (mod_val == 1ULL) {
    return 1ULL;
  }
  u64 rem = 0ULL;
  u64 idx = limb_cnt;
  while (idx > 0ULL) {
    idx = idx - 1ULL;
    u64 w = cpc_rd_u64(lit_base, limb_off + idx);
    u64 bit_i = 64ULL;
    while (bit_i > 0ULL) {
      bit_i = bit_i - 1ULL;
      u64 diff = mod_val - rem;
      if (rem >= diff) {
        rem = rem - diff;
      } else {
        rem = rem + rem;
      }
      if (((w >> bit_i) & 1ULL) != 0ULL) {
        if (rem == mod_val - 1ULL) {
          rem = 0ULL;
        } else {
          rem = rem + 1ULL;
        }
      }
    }
  }
  return (cpc_gcd64(rem, mod_val) == 1ULL) ? 1ULL : 0ULL;
}

u64 cpc_check_op_real(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                      u32 self_id, u32 op, u64 decl_sp) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, self_id);
  u32 ar = nr->op_ar >> 16u;
  u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
  if (op == CPC_OP_TO_REAL) {
    if (cnt != 1u || decl_sp != CPC_SPACK_REAL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_INT) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_TO_INT) {
    if (cnt != 1u || decl_sp != CPC_SPACK_INT) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_REAL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_IS_INT) {
    if (cnt != 1u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_REAL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_REAL_NEG_OP || op == CPC_OP_REAL_ABS || op == CPC_OP_REAL_DIV_ZERO) {
    if (cnt != 1u || decl_sp != CPC_SPACK_REAL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_REAL) ? 1ULL : 0ULL;
  }
  if (op == CPC_OP_REAL_ADD || op == CPC_OP_REAL_MUL) {
    if (cnt < 2u || decl_sp != CPC_SPACK_REAL) {
      return 0ULL;
    }
    return cpc_all_children_spack(in0_ptr, cert_ptr, is_cert, self_id, CPC_SPACK_REAL);
  }
  if (op == CPC_OP_REAL_SUB || op == CPC_OP_REAL_DIV || op == CPC_OP_REAL_DIV_TOTAL) {
    if (cnt != 2u || decl_sp != CPC_SPACK_REAL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_REAL &&
            cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == CPC_SPACK_REAL)
      ? 1ULL : 0ULL;
  }
  if (op >= CPC_OP_REAL_LE && op <= CPC_OP_REAL_GT) {
    if (cnt != 2u || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) == CPC_SPACK_REAL &&
            cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == CPC_SPACK_REAL)
      ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_is_var_sym_node(u64 in0_ptr, u64 cert_ptr, u32 nid) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nid);
  u32 want_op_ar = CPC_OP_SYM_REF | (CPC_AR_SYM_REF << 16u);
  if (nr->op_ar != want_op_ar || nr->a1 != 0u) {
    return 0ULL;
  }
  u64 sym_addr = (nr->a0 < ph->n_syms)
    ? (in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)nr->a0) << 4ULL))
    : (cert_ptr + CPC_CERT_HDR_BYTES +
        (((u64)((const CpcCertHdr *)cert_ptr)->n_sorts_x +
          (u64)(nr->a0 - ph->n_syms)) << 4ULL));
  const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
  return ((yr->kind_arity & 0xFFu) == CPC_SYM_VAR) ? 1ULL : 0ULL;
}

u64 cpc_check_node_dt_quant(u64 in0_ptr, u64 cert_ptr, u32 is_cert, u32 self_id) {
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
  if (op == CPC_OP_DT_TESTER) {
    if (ar != CPC_AR_INLINE2 || decl_sp != CPC_SPACK_BOOL ||
        nr->a0 >= sym_bound || nr->a1 >= self_id) {
      return 0ULL;
    }
    u64 sym_addr = (nr->a0 < ph->n_syms)
      ? (in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)nr->a0) << 4ULL))
      : (cert_ptr + CPC_CERT_HDR_BYTES +
          (((u64)((const CpcCertHdr *)cert_ptr)->n_sorts_x +
            (u64)(nr->a0 - ph->n_syms)) << 4ULL));
    const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
    if ((yr->kind_arity & 0xFFu) != CPC_SYM_CTOR) {
      return 0ULL;
    }
    u64 ret_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort);
    if ((ret_sp >> 32ULL) != CPC_SPACK_DT_TAG) {
      return 0ULL;
    }
    return (cpc_node_spack(in0_ptr, cert_ptr, nr->a1) == ret_sp) ? 1ULL : 0ULL;
  }
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (op == CPC_OP_DT_UPDATER) {
    if (ar != CPC_AR_POOLED || nr->a1 != 3u || (u64)nr->a0 + 3ULL > (u64)local_n_pool) {
      return 0ULL;
    }
    u32 sel_sym = cpc_rd_u32(pool_base, (u64)nr->a0);
    u32 scrut = cpc_rd_u32(pool_base, (u64)nr->a0 + 1ULL);
    u32 new_val = cpc_rd_u32(pool_base, (u64)nr->a0 + 2ULL);
    if (sel_sym >= sym_bound || scrut >= self_id || new_val >= self_id) {
      return 0ULL;
    }
    u64 sym_addr = 0ULL;
    u64 sym_pool_base = 0ULL;
    if (sel_sym < ph->n_syms) {
      sym_addr = in0_ptr + CPC_PROB_HDR_BYTES + (((u64)ph->n_sorts + (u64)sel_sym) << 4ULL);
      sym_pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, 0u);
    } else {
      const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
      sym_addr = cert_ptr + CPC_CERT_HDR_BYTES +
        (((u64)ch->n_sorts_x + (u64)(sel_sym - ph->n_syms)) << 4ULL);
      sym_pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, 1u);
    }
    const CpcSymRec *yr = (const CpcSymRec *)sym_addr;
    if ((yr->kind_arity & 0xFFu) != CPC_SYM_SEL || (yr->kind_arity >> 8u) != 1u) {
      return 0ULL;
    }
    u64 scrut_sp = cpc_node_spack(in0_ptr, cert_ptr, scrut);
    if ((scrut_sp >> 32ULL) != CPC_SPACK_DT_TAG || decl_sp != scrut_sp) {
      return 0ULL;
    }
    u32 sel_arg_sid = cpc_rd_u32(sym_pool_base, (u64)yr->arg_pool_off);
    if (cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, sel_arg_sid) != scrut_sp) {
      return 0ULL;
    }
    u64 sel_ret_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort);
    if (sel_ret_sp != cpc_node_spack(in0_ptr, cert_ptr, new_val)) {
      return 0ULL;
    }
    if ((sel_ret_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
      const CpcNodeRec *nvr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, new_val);
      if (yr->ret_sort != nvr->sort_id) {
        return 0ULL;
      }
    }
    return 1ULL;
  }
  if (op == CPC_OP_FORALL || op == CPC_OP_EXISTS) {
    if (ar != CPC_AR_POOLED || nr->a1 < 2u ||
        (u64)nr->a0 + (u64)nr->a1 > (u64)local_n_pool || decl_sp != CPC_SPACK_BOOL) {
      return 0ULL;
    }
    if (cpc_check_pool_lt(pool_base, nr->a0, nr->a1, self_id) == 0ULL) {
      return 0ULL;
    }
    u32 n_vars = nr->a1 - 1u;
    u32 j = 0u;
    while (j < n_vars) {
      u32 vid = cpc_rd_u32(pool_base, (u64)nr->a0 + (u64)j);
      if (cpc_is_var_sym_node(in0_ptr, cert_ptr, vid) == 0ULL) {
        return 0ULL;
      }
      j = j + 1u;
    }
    u32 body = cpc_rd_u32(pool_base, (u64)nr->a0 + (u64)n_vars);
    return (cpc_node_spack(in0_ptr, cert_ptr, body) == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 cpc_check_node_sym_mode(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                            u32 self_id, u64 mode_flags) {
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
    u32 skind = yr->kind_arity & 0xFFu;
    if ((yr->kind_arity >> 8u) != 0u) {
      return 0ULL;
    }
    if (skind == CPC_SYM_VAR && yr->ret_sort != nr->sort_id) {
      return 0ULL;
    }
    if (cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort) != decl_sp) {
      return 0ULL;
    }
    if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && yr->ret_sort != nr->sort_id) {
      return 0ULL;
    }
    return 1ULL;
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
  u32 skind = yr->kind_arity & 0xFFu;
  if (skind != CPC_SYM_FUN) {
    if ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) == 0ULL ||
        (skind != CPC_SYM_CTOR && skind != CPC_SYM_SEL)) {
      return 0ULL;
    }
  }
  u32 arg_cnt = nr->a1 - 1u;
  if ((yr->kind_arity >> 8u) != arg_cnt) {
    return 0ULL;
  }
  if (cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, yr->ret_sort) != decl_sp) {
    return 0ULL;
  }
  if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && yr->ret_sort != nr->sort_id) {
    return 0ULL;
  }
  if (cpc_check_pool_lt(node_pool_base, nr->a0 + 1u, arg_cnt, self_id) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_sym_app_args(
        in0_ptr, cert_ptr,
        node_pool_base + (((u64)nr->a0 + 1ULL) << 2ULL),
        sym_pool_base + ((u64)yr->arg_pool_off << 2ULL),
        arg_cnt) == 0ULL) {
    return 0ULL;
  }
  u32 j = 0u;
  while (j < arg_cnt) {
    u32 dom_sid = cpc_rd_u32(sym_pool_base, (u64)yr->arg_pool_off + (u64)j);
    u64 dom_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, dom_sid);
    if ((dom_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
      u32 cid = cpc_rd_u32(node_pool_base, (u64)nr->a0 + 1ULL + (u64)j);
      const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cid);
      if (cnr->sort_id != dom_sid) {
        return 0ULL;
      }
    }
    j = j + 1u;
  }
  return 1ULL;
}

u64 cpc_check_one_node_mode(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                            u32 self_id, u64 mode_flags) {
  if (mode_flags == 0ULL) {
    return cpc_check_one_node(in0_ptr, cert_ptr, is_cert, self_id);
  }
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
    return cpc_check_node_sym_mode(in0_ptr, cert_ptr, is_cert, self_id, mode_flags);
  }
  u64 decl_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, nr->sort_id);
  u64 pool_base = cpc_local_pool_base(in0_ptr, cert_ptr, is_cert);
  if (ar == CPC_AR_LITERAL) {
    u64 buf_ptr = (is_cert == 0u) ? in0_ptr : cert_ptr;
    u64 pool_off = pool_base - buf_ptr;
    u64 lit_off = (pool_off + ((u64)local_n_pool << 2ULL) + 7ULL) & ~7ULL;
    if (op == CPC_OP_REAL_LIT) {
      if ((mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL || decl_sp != CPC_SPACK_REAL) {
        return 0ULL;
      }
      return cpc_check_real_lit(buf_ptr + lit_off, local_n_lit, nr->a0, nr->a1);
    }
    return cpc_check_node_lit(buf_ptr + lit_off, local_n_lit, op, decl_sp, nr->a0, nr->a1);
  }
  if (op == CPC_OP_DT_TESTER || op == CPC_OP_DT_UPDATER ||
      op == CPC_OP_FORALL || op == CPC_OP_EXISTS) {
    if ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) == 0ULL) {
      return 0ULL;
    }
    return cpc_check_node_dt_quant(in0_ptr, cert_ptr, is_cert, self_id);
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
    if (cpc_check_op_core(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp) == 0ULL) {
      return 0ULL;
    }
    if (op == CPC_OP_PURIFY) {
      if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
        const CpcNodeRec *c0r = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a0);
        if (c0r->sort_id != nr->sort_id) {
          return 0ULL;
        }
      }
    } else if (op == CPC_OP_ITE) {
      if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
        u32 c1 = cpc_rd_u32(pool_base, (u64)nr->a0 + 1ULL);
        u32 c2 = cpc_rd_u32(pool_base, (u64)nr->a0 + 2ULL);
        const CpcNodeRec *c1r = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, c1);
        const CpcNodeRec *c2r = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, c2);
        if (c1r->sort_id != nr->sort_id || c2r->sort_id != nr->sort_id) {
          return 0ULL;
        }
      }
    } else if (op == CPC_OP_EQ || op == CPC_OP_DISTINCT) {
      u32 cnt = (ar == CPC_AR_POOLED) ? nr->a1 : ar;
      u32 c0 = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, 0u);
      if ((cpc_node_spack(in0_ptr, cert_ptr, c0) >> 32ULL) == CPC_SPACK_ARRAY_TAG) {
        u32 want_sid = ((const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, c0))->sort_id;
        u32 j = 1u;
        while (j < cnt) {
          u32 cj = cpc_op_child_at(pool_base, ar, nr->a0, nr->a1, j);
          if (((const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cj))->sort_id != want_sid) {
            return 0ULL;
          }
          j = j + 1u;
        }
      }
    }
    return 1ULL;
  }
  if ((op >= CPC_OP_INT_NEG_OP && op <= CPC_OP_INT_IS_POW2) ||
      op == CPC_OP_INT_DIV_ZERO || op == CPC_OP_MOD_BY_ZERO) {
    return cpc_check_op_int(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if ((op >= CPC_OP_TO_REAL && op <= CPC_OP_REAL_GT) || op == CPC_OP_REAL_DIV_ZERO) {
    if ((mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL) {
      return 0ULL;
    }
    return cpc_check_op_real(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if ((op >= CPC_OP_BV_EXTRACT && op <= CPC_OP_BV_ROT_RIGHT) || op == CPC_OP_INT_TO_BV) {
    return cpc_check_op_bv_idx(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if (op >= CPC_OP_BV_NOT && op <= CPC_OP_BV_SIZE) {
    return cpc_check_op_bv_simple(in0_ptr, cert_ptr, is_cert, self_id, op, decl_sp);
  }
  if ((op >= CPC_OP_ARRAY_SELECT && op <= CPC_OP_ARRAY_CONST) || op == CPC_OP_ARRAY_DEQ_DIFF) {
    if ((mode_flags & CPC_MODE_ALLOW_SUB_EXT) == 0ULL) {
      return 0ULL;
    }
    if (op == CPC_OP_ARRAY_SELECT) {
      if (ar != CPC_AR_INLINE2) {
        return 0ULL;
      }
      const CpcNodeRec *arr_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a0);
      const CpcNodeRec *idx_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a1);
      u32 arr_sid = arr_nr->sort_id;
      u64 asr_addr = (arr_sid < ph->n_sorts)
        ? (in0_ptr + CPC_PROB_HDR_BYTES + ((u64)arr_sid << 4ULL))
        : (cert_ptr + CPC_CERT_HDR_BYTES + ((u64)(arr_sid - ph->n_sorts) << 4ULL));
      const CpcSortRec *asr = (const CpcSortRec *)asr_addr;
      if (asr->kind != CPC_SORT_ARRAY) {
        return 0ULL;
      }
      u64 idx_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, idx_nr->sort_id);
      if (idx_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, asr->a)) {
        return 0ULL;
      }
      if ((idx_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && idx_nr->sort_id != asr->a) {
        return 0ULL;
      }
      if (decl_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, asr->b)) {
        return 0ULL;
      }
      if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && nr->sort_id != asr->b) {
        return 0ULL;
      }
      return 1ULL;
    }
    if (op == CPC_OP_ARRAY_STORE) {
      if (ar != CPC_AR_POOLED || nr->a1 != 3u) {
        return 0ULL;
      }
      u32 arr_c = cpc_rd_u32(pool_base, (u64)nr->a0);
      u32 idx_c = cpc_rd_u32(pool_base, (u64)nr->a0 + 1ULL);
      u32 val_c = cpc_rd_u32(pool_base, (u64)nr->a0 + 2ULL);
      const CpcNodeRec *arr_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, arr_c);
      const CpcNodeRec *idx_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, idx_c);
      const CpcNodeRec *val_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, val_c);
      u32 arr_sid = arr_nr->sort_id;
      if (nr->sort_id != arr_sid) {
        return 0ULL;
      }
      u64 asr_addr = (arr_sid < ph->n_sorts)
        ? (in0_ptr + CPC_PROB_HDR_BYTES + ((u64)arr_sid << 4ULL))
        : (cert_ptr + CPC_CERT_HDR_BYTES + ((u64)(arr_sid - ph->n_sorts) << 4ULL));
      const CpcSortRec *asr = (const CpcSortRec *)asr_addr;
      if (asr->kind != CPC_SORT_ARRAY) {
        return 0ULL;
      }
      u64 idx_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, idx_nr->sort_id);
      if (idx_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, asr->a)) {
        return 0ULL;
      }
      if ((idx_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && idx_nr->sort_id != asr->a) {
        return 0ULL;
      }
      u64 val_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, val_nr->sort_id);
      if (val_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, asr->b)) {
        return 0ULL;
      }
      if ((val_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && val_nr->sort_id != asr->b) {
        return 0ULL;
      }
      return 1ULL;
    }
    if (op == CPC_OP_ARRAY_CONST) {
      if (ar != CPC_AR_INLINE1) {
        return 0ULL;
      }
      const CpcNodeRec *val_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a0);
      u32 self_sid = nr->sort_id;
      u64 ssr_addr = (self_sid < ph->n_sorts)
        ? (in0_ptr + CPC_PROB_HDR_BYTES + ((u64)self_sid << 4ULL))
        : (cert_ptr + CPC_CERT_HDR_BYTES + ((u64)(self_sid - ph->n_sorts) << 4ULL));
      const CpcSortRec *ssr = (const CpcSortRec *)ssr_addr;
      if (ssr->kind != CPC_SORT_ARRAY) {
        return 0ULL;
      }
      u64 val_sp = cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, val_nr->sort_id);
      if (val_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, ssr->b)) {
        return 0ULL;
      }
      if ((val_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && val_nr->sort_id != ssr->b) {
        return 0ULL;
      }
      return 1ULL;
    }
    if (ar != CPC_AR_INLINE2) {
      return 0ULL;
    }
    const CpcNodeRec *a_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a0);
    const CpcNodeRec *b_nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, nr->a1);
    u32 a_sid = a_nr->sort_id;
    if (a_sid != b_nr->sort_id) {
      return 0ULL;
    }
    u64 asr_addr = (a_sid < ph->n_sorts)
      ? (in0_ptr + CPC_PROB_HDR_BYTES + ((u64)a_sid << 4ULL))
      : (cert_ptr + CPC_CERT_HDR_BYTES + ((u64)(a_sid - ph->n_sorts) << 4ULL));
    const CpcSortRec *asr = (const CpcSortRec *)asr_addr;
    if (asr->kind != CPC_SORT_ARRAY) {
      return 0ULL;
    }
    if (decl_sp != cpc_sort_pack(in0_ptr, cert_ptr, ph->n_sorts, asr->a)) {
      return 0ULL;
    }
    if ((decl_sp >> 32ULL) == CPC_SPACK_ARRAY_TAG && nr->sort_id != asr->a) {
      return 0ULL;
    }
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_check_node_table_mode(u64 in0_ptr, u64 cert_ptr, u32 is_cert,
                              u32 count, u64 mode_flags) {
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u32 base_id = (is_cert == 0u) ? 0u : ph->n_nodes;
  u32 k = 0u;
  while (k < count) {
    if (cpc_check_one_node_mode(in0_ptr, cert_ptr, is_cert, base_id + k, mode_flags) == 0ULL) {
      return 0ULL;
    }
    k = k + 1u;
  }
  return 1ULL;
}

u64 cpc_validate_prob_mode(u64 in0_ptr, u64 in0_len, u64 mode_flags) {
  if (mode_flags == 0ULL) {
    return cpc_validate_prob(in0_ptr, in0_len);
  }
  if (cpc_prob_hdr_ok_mode(in0_ptr, in0_len, mode_flags) == 0ULL) {
    return 0ULL;
  }
  const CpcProbHdr *ph = (const CpcProbHdr *)in0_ptr;
  u64 sort_off = CPC_PROB_HDR_BYTES;
  u64 pool_off = sort_off +
    (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
  u64 lit_off = (pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
  u64 assert_off = lit_off + ((u64)ph->n_lit << 3ULL);
  u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
  if (cpc_check_sort_table_mode(in0_ptr + sort_off, ph->n_sorts, 0u, mode_flags) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_sym_table_mode(in0_ptr, in0_ptr, 0u, mode_flags) == 0ULL) {
    return 0ULL;
  }
  if ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) != 0ULL) {
    if (cpc_validate_dt(in0_ptr) == 0ULL) {
      return 0ULL;
    }
  }
  if (cpc_check_node_table_mode(in0_ptr, in0_ptr, 0u, ph->n_nodes, mode_flags) == 0ULL) {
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

u64 cpc_validate_cert_core_mode(u64 in0_ptr, u64 in0_len, u64 cert_ptr,
                                u64 cert_len, u64 mode_flags) {
  if (mode_flags == 0ULL) {
    return cpc_validate_cert_core(in0_ptr, in0_len, cert_ptr, cert_len);
  }
  (void)in0_len;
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
  u64 sort_x_base = cert_ptr + CPC_CERT_HDR_BYTES;
  if (cpc_check_sort_table_mode(sort_x_base, ch->n_sorts_x, ph->n_sorts, mode_flags) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_sym_table_mode(in0_ptr, cert_ptr, 1u, mode_flags) == 0ULL) {
    return 0ULL;
  }
  if (cpc_check_node_table_mode(in0_ptr, cert_ptr, 1u, ch->n_nodes_x, mode_flags) == 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

u64 cpc_validate_cert_mode(u64 in0_ptr, u64 in0_len, u64 cert_ptr,
                           u64 cert_len, u64 mode_flags) {
  if (cpc_validate_prob_mode(in0_ptr, in0_len, mode_flags) == 0ULL) {
    return 0ULL;
  }
  return cpc_validate_cert_core_mode(in0_ptr, in0_len, cert_ptr, cert_len, mode_flags);
}

u64 cpc_validate_dag_sundance(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                              u64 work_ptr, u64 work_len) {
  if (cpc_validate_cert_mode(in0_ptr, in0_len, cert_ptr, cert_len, CPC_MODE_SUNDANCE) == 0ULL) {
    return 0ULL;
  }
  return cpc_carve_work(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len);
}
"

/-- Combined 66-function list (`cpc_validate_fns ++ cpc_validate_ext_fns`). -/
@[expose] def cpcValidateExtFns : List Fn :=
  cpc_validate_fns ++ cpc_validate_ext_fns

/-- Closed acyclic `LeanQbe.T.Module` for mode-parameterized Pass-1 validation (`0` externs). -/
@[expose] def cpcValidateExtMod : LeanQbe.T.Module :=
  { fns := cpcValidateExtFns, externs := [], exits := [] }

theorem cpcValidateExtMod_fns : cpcValidateExtMod.fns = cpcValidateExtFns := rfl

theorem cpcValidateExtMod_externs : cpcValidateExtMod.externs = [] := rfl

theorem cpcValidateExtMod_exits : cpcValidateExtMod.exits = [] := rfl

theorem cpcValidateExtMod_checkAcyclic : cpcValidateExtMod.checkAcyclic = true := by
  c0_kernel_rfl

theorem cpcValidateExtMod_len : cpcValidateExtMod.fns.length = 66 := rfl

theorem cpcValidateExtMod_wf : ∀ f ∈ cpcValidateExtMod.fns, f.Wf := by
  intro f hf
  simp only [cpcValidateExtMod, cpcValidateExtFns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact cpcValidateMod_wf f h1
  · exact fns_wf f h2

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
