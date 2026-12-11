/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubFns
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
meta import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared `StepOp.subArt` (`0x0088`) General 47-Op Bitblast+LRAT Checker (`Cpc.CheckCore.Src.SubArt`)

Zero-recursion, `<= 6`-arg C0 sub-checker for `StepOp.subArt` (`0x0088`, `flags = 0`, `n_arg = 2`)
over unified `CpcState` (`PROB ‖ CERT.NODEX`) and `O(1)` `step_ptr`:
- Routes strictly by `CPC_STEP_SUB_ART` (`0x0088`, `flags == 0u`, `na == 2u`), never by `"BVP1"`
  magic-byte sniffing (`S4-03`).
- `cpc_bv_lower_verify` checks structural lowering equivalence between the `PROB ‖ CERT.NODEX`
  47-op BV / Core Bool / `ArithBvConv` DAG and the 32-bit `BVP1` program, plus `O(1)` verification
  of purified definitional conjuncts (`ite`, `bvudiv`, `bvcomp`, `bvsdiv`, `bvsrem`, `bvsmod`) and
  local premise/conclusion root-spine justification.
- `cpc_check_sub_art` invokes already-verified `bbCoreFns` (`bv_validate`, `bv_init_workspace`,
  `bv_eval_program`, `bv_coi_mark`, `bv_dimacs_write`) and `lrat_check_bytes` over workspace
  scratch memory (`work_ptr + st->scratch_off`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt

open LeanQbe.T
open LeanQbe.T.Frontend.C0

public section

run_cmd elabProjectC0 (postlude := true) `cpc_sub_art "
#include \"cpc_internal.h\"
#include \"cpc_rules_internal.h\"
#include \"bitblast_internal.h\"

#define CPC_ART_MAX_COUNT 0x04000000ULL

extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_rd_u64(u64 base, u64 qword_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_nat_lit(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_aux_rd32(u64 base, u64 byte_off);
extern u64 cpc_cert_aux_off(u64 cert_ptr);
extern u64 cpc_node_lit_base(u64 in0_ptr, u64 cert_ptr, u32 nid);

extern bool bv_validate(u64 prog_ptr, u64 prog_len);
extern bool bv_init_workspace(u64 h, u64 work_base, u64 avail, u64 prog_ptr);
extern bool bv_eval_program(u64 h);
extern void bv_coi_mark(u64 h, u32 root);
extern bool bv_dimacs_write(u64 h, u32 root);
extern u64 lrat_check_bytes(u64 cnf_ptr, u64 cnf_len, u64 prf_ptr, u64 prf_len,
                            u64 work_ptr, u64 work_len);

u64 cpc_bvp_node_off(u64 prog_ptr, u64 nid) {
  u64 nv = cpc_aux_rd32(prog_ptr, 8ULL);
  u64 nc = cpc_aux_rd32(prog_ptr, 16ULL);
  return 32ULL + nv * 8ULL + nc * 4ULL + nid * 20ULL;
}

u64 cpc_bvp_get_arg(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 field) {
  if (nid >= cpc_aux_rd32(prog_ptr, 12ULL)) { return (u64)CPC_NONE_ID; }
  u64 off = cpc_bvp_node_off(prog_ptr, nid);
  if (cpc_aux_rd32(prog_ptr, off) != op) { return (u64)CPC_NONE_ID; }
  if (cpc_aux_rd32(prog_ptr, off + 4ULL) != w) { return (u64)CPC_NONE_ID; }
  return cpc_aux_rd32(prog_ptr, off + (2ULL + field) * 4ULL);
}

u64 cpc_bvp_match_l(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 want_a) {
  if (want_a == (u64)CPC_NONE_ID) { return (u64)CPC_NONE_ID; }
  if (cpc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL) != want_a) { return (u64)CPC_NONE_ID; }
  return cpc_bvp_get_arg(prog_ptr, nid, op, w, 1ULL);
}

u64 cpc_bvp_match_r(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 want_b) {
  if (want_b == (u64)CPC_NONE_ID) { return (u64)CPC_NONE_ID; }
  if (cpc_bvp_get_arg(prog_ptr, nid, op, w, 1ULL) != want_b) { return (u64)CPC_NONE_ID; }
  return cpc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL);
}

u64 cpc_bvp_match_un(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 a) {
  if (a == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cpc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL) != a) { return 0ULL; }
  return 1ULL;
}

u64 cpc_bvp_match_bin(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 a, u64 b) {
  if (b == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cpc_bvp_match_l(prog_ptr, nid, op, w, a) != b) { return 0ULL; }
  return 1ULL;
}

u64 cpc_bvp_check_u32_const(u64 prog_ptr, u64 nid, u64 w, u64 low_word) {
  if (w == 0ULL) { return 0ULL; }
  u64 cw_off = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_CONST, w, 0ULL);
  if (cw_off == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 cw_base = 32ULL + cpc_aux_rd32(prog_ptr, 8ULL) * 8ULL;
  u64 nw = (w + 31ULL) >> 5ULL;
  u64 top_bits = 32ULL - ((32ULL - (w & 31ULL)) & 31ULL);
  u64 top_mask = (1ULL << top_bits) - 1ULL;
  if (nw == 1ULL) {
    u64 got0 = cpc_aux_rd32(prog_ptr, cw_base + cw_off * 4ULL) & top_mask;
    if (got0 != (low_word & top_mask)) { return 0ULL; }
    return 1ULL;
  }
  if (cpc_aux_rd32(prog_ptr, cw_base + cw_off * 4ULL) != low_word) { return 0ULL; }
  u64 j = 1ULL;
  while (j + 1ULL < nw) {
    if (cpc_aux_rd32(prog_ptr, cw_base + (cw_off + j) * 4ULL) != 0ULL) { return 0ULL; }
    j = j + 1ULL;
  }
  u64 got_top = cpc_aux_rd32(prog_ptr, cw_base + (cw_off + (nw - 1ULL)) * 4ULL) & top_mask;
  if (got_top != 0ULL) { return 0ULL; }
  return 1ULL;
}

u64 cpc_bvp_check_const_special(u64 prog_ptr, u64 nid, u64 w, u64 is_intmin) {
  if (w == 0ULL) { return 0ULL; }
  if (is_intmin == 0ULL) {
    u64 z = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_NOT, w, 0ULL);
    if (z == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_u32_const(prog_ptr, z, w, 0ULL);
  }
  if (w == 1ULL) { return cpc_bvp_check_u32_const(prog_ptr, nid, 1ULL, 1ULL); }
  u64 hi = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_APPEND, w, 0ULL);
  if (hi == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 lo = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_APPEND, w, 1ULL);
  if (lo == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cpc_bvp_check_u32_const(prog_ptr, hi, 1ULL, 1ULL) == 0ULL) { return 0ULL; }
  return cpc_bvp_check_u32_const(prog_ptr, lo, w - 1ULL, 0ULL);
}

u64 cpc_art_limb_word32(u64 lit_base, u64 n_limbs, u64 j) {
  u64 lidx = j >> 1ULL;
  if (lidx >= n_limbs) { return 0ULL; }
  u64 limb = cpc_rd_u64(lit_base, lidx);
  return (limb >> ((j & 1ULL) << 5ULL)) & 0xFFFFFFFFULL;
}

u64 cpc_bvp_check_limbs_const(u64 lit_base, u64 n_limbs,
                              u64 prog_ptr, u64 nid, u64 w) {
  if (w == 0ULL) { return 0ULL; }
  u64 cw_off = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_CONST, w, 0ULL);
  if (cw_off == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 cw_base = 32ULL + cpc_aux_rd32(prog_ptr, 8ULL) * 8ULL;
  u64 nw = (w + 31ULL) >> 5ULL;
  u64 top_bits = 32ULL - ((32ULL - (w & 31ULL)) & 31ULL);
  u64 top_mask = (1ULL << top_bits) - 1ULL;
  u64 j = 0ULL;
  while (j + 1ULL < nw) {
    u64 exp = cpc_art_limb_word32(lit_base, n_limbs, j);
    u64 got = cpc_aux_rd32(prog_ptr, cw_base + (cw_off + j) * 4ULL);
    if (got != exp) { return 0ULL; }
    j = j + 1ULL;
  }
  u64 last = nw - 1ULL;
  u64 exp_top = cpc_art_limb_word32(lit_base, n_limbs, last) & top_mask;
  u64 got_top = cpc_aux_rd32(prog_ptr, cw_base + (cw_off + last) * 4ULL) & top_mask;
  if (got_top != exp_top) { return 0ULL; }
  return 1ULL;
}

u64 cpc_bvp_check_neg(u64 prog_ptr, u64 nid, u64 w, u64 x) {
  u64 nx = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_ADD, w, 0ULL);
  if (nx == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 one = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_ADD, w, 1ULL);
  if (one == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cpc_bvp_match_un(prog_ptr, nx, (u64)BV_OP_NOT, w, x) == 0ULL) { return 0ULL; }
  return cpc_bvp_check_u32_const(prog_ptr, one, w, 1ULL);
}

u64 cpc_bvp_check_ext(u64 prog_ptr, u64 nid, u64 xw, u64 x, u64 k_and_sgn) {
  u64 k = k_and_sgn >> 1ULL;
  u64 sgn = k_and_sgn & 1ULL;
  if (k == 0ULL) {
    if (nid != x) { return 0ULL; }
    return 1ULL;
  }
  if (xw == 0ULL) { return 0ULL; }
  u64 hi = cpc_bvp_match_r(prog_ptr, nid, (u64)BV_OP_APPEND, xw + k, x);
  if (hi == (u64)CPC_NONE_ID) { return 0ULL; }
  if (sgn == 0ULL) { return cpc_bvp_check_u32_const(prog_ptr, hi, k, 0ULL); }
  if (k == 1ULL) {
    if (xw == 1ULL) {
      if (hi != x) { return 0ULL; }
      return 1ULL;
    }
    return cpc_bvp_match_bin(prog_ptr, hi, (u64)BV_OP_EXTRACT, 1ULL, xw - 1ULL, x);
  }
  u64 sb = cpc_bvp_match_r(prog_ptr, hi, (u64)BV_OP_REPLICATE, k, k);
  if (sb == (u64)CPC_NONE_ID) { return 0ULL; }
  if (xw == 1ULL) {
    if (sb != x) { return 0ULL; }
    return 1ULL;
  }
  return cpc_bvp_match_bin(prog_ptr, sb, (u64)BV_OP_EXTRACT, 1ULL, xw - 1ULL, x);
}

u64 cpc_bvp_check_is_zero(u64 prog_ptr, u64 nid, u64 w, u64 x) {
  if (w == 0ULL) { return 0ULL; }
  u64 nz = cpc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_NOT, 1ULL, 0ULL);
  if (nz == (u64)CPC_NONE_ID) { return 0ULL; }
  if (w == 1ULL) {
    u64 nx1 = cpc_bvp_match_l(prog_ptr, nz, (u64)BV_OP_OR, 1ULL, x);
    if (nx1 == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_neg(prog_ptr, nx1, 1ULL, x);
  }
  u64 od = cpc_bvp_match_l(prog_ptr, nz, (u64)BV_OP_EXTRACT, 1ULL, w - 1ULL);
  if (od == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 nx = cpc_bvp_match_l(prog_ptr, od, (u64)BV_OP_OR, w, x);
  if (nx == (u64)CPC_NONE_ID) { return 0ULL; }
  return cpc_bvp_check_neg(prog_ptr, nx, w, x);
}

u64 cpc_bvp_check_fold(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                       u32 tid, u64 bvp_nid, u64 want_op) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u64 po = (u64)nr->a0;
  u64 len = (u64)nr->a1;
  if (len < 3ULL) { return 0ULL; }
  u64 sp = cpc_node_spack(in0_ptr, cert_ptr, tid);
  u64 pool_base = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
  if ((sp >> 32ULL) != CPC_SPACK_BV_TAG) {
    u64 cur_b = bvp_nid;
    u64 kb = len;
    while (kb > 1ULL) {
      kb = kb - 1ULL;
      u32 ck = cpc_rd_u32(pool_base, po + kb);
      u64 bk = cpc_aux_rd32(tmap_ptr, (u64)ck * 4ULL);
      if (bk == (u64)CPC_NONE_ID) { return 0ULL; }
      cur_b = cpc_bvp_match_r(prog_ptr, cur_b, want_op, 1ULL, bk);
      if (cur_b == (u64)CPC_NONE_ID) { return 0ULL; }
    }
    u32 c0 = cpc_rd_u32(pool_base, po);
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)c0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    if (cur_b != b0) { return 0ULL; }
    return 1ULL;
  }
  u64 cur_w = sp & 0xFFFFFFFFULL;
  u64 cur = bvp_nid;
  u64 k = len;
  if (want_op == (u64)BV_OP_APPEND) {
    while (k > 1ULL) {
      k = k - 1ULL;
      u32 ck = cpc_rd_u32(pool_base, po + k);
      u64 bk = cpc_aux_rd32(tmap_ptr, (u64)ck * 4ULL);
      if (bk == (u64)CPC_NONE_ID) { return 0ULL; }
      cur = cpc_bvp_match_r(prog_ptr, cur, want_op, cur_w, bk);
      if (cur == (u64)CPC_NONE_ID) { return 0ULL; }
      u64 cw = cpc_node_spack(in0_ptr, cert_ptr, ck) & 0xFFFFFFFFULL;
      if (cw >= cur_w) { return 0ULL; }
      cur_w = cur_w - cw;
    }
    u32 c0 = cpc_rd_u32(pool_base, po);
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)c0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    if (cur != b0) { return 0ULL; }
    return 1ULL;
  }
  while (k > 1ULL) {
    k = k - 1ULL;
    u32 ck = cpc_rd_u32(pool_base, po + k);
    u64 bk = cpc_aux_rd32(tmap_ptr, (u64)ck * 4ULL);
    if (bk == (u64)CPC_NONE_ID) { return 0ULL; }
    cur = cpc_bvp_match_r(prog_ptr, cur, want_op, cur_w, bk);
    if (cur == (u64)CPC_NONE_ID) { return 0ULL; }
  }
  u32 c0 = cpc_rd_u32(pool_base, po);
  u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)c0 * 4ULL);
  if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cur != b0) { return 0ULL; }
  return 1ULL;
}

u64 cpc_bvp_check_int_proj(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                           u32 int_tid, u64 bvp_nid, u64 w_and_safe) {
  u64 w = w_and_safe >> 1ULL;
  u64 need_safe = w_and_safe & 1ULL;
  if (w == 0ULL) { return 0ULL; }
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, int_tid);
  u32 a0 = nr->a0;
  u64 a1 = (u64)nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar == CPC_AR_LITERAL) {
    if (op == CPC_OP_INT_POS) {
      if (need_safe == 1ULL) {
        if (a1 >= 0x400000ULL) { return 0ULL; }
        if (a1 * 64ULL + 1ULL > w) { return 0ULL; }
      }
      u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, int_tid) + (u64)a0 * 8ULL;
      return cpc_bvp_check_limbs_const(lit_base, a1, prog_ptr, bvp_nid, w);
    }
    if (op == CPC_OP_INT_NEG) {
      if (need_safe == 1ULL) {
        if (a1 >= 0x400000ULL) { return 0ULL; }
        if (a1 * 64ULL + 1ULL > w) { return 0ULL; }
      }
      u64 nx = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, 0ULL);
      u64 cnode = cpc_bvp_get_arg(prog_ptr, nx, (u64)BV_OP_NOT, w, 0ULL);
      if (cnode == (u64)CPC_NONE_ID) { return 0ULL; }
      if (cpc_bvp_check_neg(prog_ptr, bvp_nid, w, cnode) == 0ULL) { return 0ULL; }
      u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, int_tid) + (u64)a0 * 8ULL;
      return cpc_bvp_check_limbs_const(lit_base, a1, prog_ptr, cnode, w);
    }
    return 0ULL;
  }
  if (ar != CPC_AR_INLINE1) { return 0ULL; }
  if (op == CPC_OP_BV_SIZE) {
    if (need_safe == 1ULL) {
      if (w < 33ULL) { return 0ULL; }
    }
    u64 xw = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
    return cpc_bvp_check_u32_const(prog_ptr, bvp_nid, w, xw);
  }
  if (op == CPC_OP_UBV_TO_INT) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 xw = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
    if (need_safe == 1ULL) {
      if (w < xw + 1ULL) { return 0ULL; }
    }
    if (w == xw) {
      if (bvp_nid != bx) { return 0ULL; }
      return 1ULL;
    }
    if (w < xw) { return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EXTRACT, w, 0ULL, bx); }
    return cpc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, (w - xw) << 1ULL);
  }
  if (op == CPC_OP_SBV_TO_INT) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 xw = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
    if (need_safe == 1ULL) {
      if (w < xw) { return 0ULL; }
    }
    if (w == xw) {
      if (bvp_nid != bx) { return 0ULL; }
      return 1ULL;
    }
    if (w < xw) { return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EXTRACT, w, 0ULL, bx); }
    return cpc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, ((w - xw) << 1ULL) | 1ULL);
  }
  return 0ULL;
}

u64 cpc_bvp_check_bv_simple(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                            u64 vmap_ptr, u32 tid, u64 bvp_nid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  u64 w = cpc_node_spack(in0_ptr, cert_ptr, tid) & 0xFFFFFFFFULL;
  u64 slot = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_VAR, w, 0ULL);
  if (slot < cpc_aux_rd32(prog_ptr, 8ULL)) {
    if (cpc_aux_rd32(vmap_ptr, slot * 4ULL) == (u64)tid) { return 1ULL; }
  }
  if (ar == CPC_AR_LITERAL) {
    if (op != CPC_OP_BV_LIT) { return 0ULL; }
    u64 lit_base = cpc_node_lit_base(in0_ptr, cert_ptr, tid) + (u64)a0 * 8ULL;
    return cpc_bvp_check_limbs_const(lit_base, (u64)a1, prog_ptr, bvp_nid, w);
  }
  if (ar == CPC_AR_INLINE1) {
    if (op == CPC_OP_PURIFY) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      if (bvp_nid != b0) { return 0ULL; }
      return 1ULL;
    }
    if (op == CPC_OP_BV_NOT) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      return cpc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, b0);
    }
    if (op == CPC_OP_BV_NEG) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      return cpc_bvp_check_neg(prog_ptr, bvp_nid, w, b0);
    }
    return 0ULL;
  }
  if (ar != CPC_AR_INLINE2) { return 0ULL; }
  if (op < CPC_OP_BV_AND) { return 0ULL; }
  if (op > CPC_OP_BV_CONCAT) { return 0ULL; }
  u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
  if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
  if (b1 == (u64)CPC_NONE_ID) { return 0ULL; }
  if (op == CPC_OP_BV_AND) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_AND, w, b0, b1);
  }
  if (op == CPC_OP_BV_OR) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, b0, b1);
  }
  if (op == CPC_OP_BV_XOR) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_XOR, w, b0, b1);
  }
  if (op == CPC_OP_BV_ADD) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, b0, b1);
  }
  if (op == CPC_OP_BV_MUL) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_MUL, w, b0, b1);
  }
  if (op == CPC_OP_BV_UREM) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_UMOD, w, b0, b1);
  }
  if (op == CPC_OP_BV_SHL) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_SHL, w, b0, b1);
  }
  if (op == CPC_OP_BV_LSHR) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_USHR, w, b0, b1);
  }
  if (op == CPC_OP_BV_ASHR) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ASHR, w, b0, b1);
  }
  if (op == CPC_OP_BV_CONCAT) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_APPEND, w, b0, b1);
  }
  if (op == CPC_OP_BV_NAND) {
    u64 inner = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, 0ULL);
    return cpc_bvp_match_bin(prog_ptr, inner, (u64)BV_OP_AND, w, b0, b1);
  }
  if (op == CPC_OP_BV_NOR) {
    u64 inner = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, 0ULL);
    return cpc_bvp_match_bin(prog_ptr, inner, (u64)BV_OP_OR, w, b0, b1);
  }
  if (op == CPC_OP_BV_XNOR) {
    u64 inner = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, 0ULL);
    return cpc_bvp_match_bin(prog_ptr, inner, (u64)BV_OP_XOR, w, b0, b1);
  }
  if (op == CPC_OP_BV_SUB) {
    u64 ny = cpc_bvp_match_l(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, b0);
    return cpc_bvp_check_neg(prog_ptr, ny, w, b1);
  }
  return 0ULL;
}

u64 cpc_bvp_check_bv_ext(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr, u32 tid, u64 bvp_nid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  u64 w = cpc_node_spack(in0_ptr, cert_ptr, tid) & 0xFFFFFFFFULL;
  if (ar == CPC_AR_INLINE2) {
    if (op == CPC_OP_BV_UDIV) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
      if (b1 == (u64)CPC_NONE_ID) { return 0ULL; }
      u64 q = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, 0ULL);
      u64 msk = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, 1ULL);
      if (cpc_bvp_match_bin(prog_ptr, q, (u64)BV_OP_UDIV, w, b0, b1) == 0ULL) { return 0ULL; }
      if (w == 1ULL) { return cpc_bvp_check_is_zero(prog_ptr, msk, 1ULL, b1); }
      u64 yz = cpc_bvp_match_r(prog_ptr, msk, (u64)BV_OP_REPLICATE, w, w);
      return cpc_bvp_check_is_zero(prog_ptr, yz, w, b1);
    }
    if (op == CPC_OP_BV_COMP) {
      if (w != 1ULL) { return 0ULL; }
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
      if (b1 == (u64)CPC_NONE_ID) { return 0ULL; }
      u64 cw = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
      u64 nz = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, 1ULL, 0ULL);
      if (cw == 1ULL) {
        u64 d1 = cpc_bvp_get_arg(prog_ptr, nz, (u64)BV_OP_OR, 1ULL, 0ULL);
        if (cpc_bvp_match_bin(prog_ptr, d1, (u64)BV_OP_XOR, 1ULL, b0, b1) == 0ULL) { return 0ULL; }
        return cpc_bvp_check_is_zero(prog_ptr, bvp_nid, 1ULL, d1);
      }
      u64 od = cpc_bvp_match_l(prog_ptr, nz, (u64)BV_OP_EXTRACT, 1ULL, cw - 1ULL);
      u64 d = cpc_bvp_get_arg(prog_ptr, od, (u64)BV_OP_OR, cw, 0ULL);
      if (cpc_bvp_match_bin(prog_ptr, d, (u64)BV_OP_XOR, cw, b0, b1) == 0ULL) { return 0ULL; }
      return cpc_bvp_check_is_zero(prog_ptr, bvp_nid, cw, d);
    }
    if (op == CPC_OP_INT_TO_BV) {
      u64 k = cpc_node_nat_lit(in0_ptr, cert_ptr, a0);
      if (k >= CPC_BIG_NAT) { return 0ULL; }
      if (k != w) { return 0ULL; }
      return cpc_bvp_check_int_proj(work_ptr, prog_ptr, tmap_ptr, a1, bvp_nid, w << 1ULL);
    }
    if (op < CPC_OP_BV_ZERO_EXT) { return 0ULL; }
    if (op > CPC_OP_BV_ROT_RIGHT) { return 0ULL; }
    u64 k = cpc_node_nat_lit(in0_ptr, cert_ptr, a0);
    if (k >= CPC_BIG_NAT) { return 0ULL; }
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 xw = cpc_node_spack(in0_ptr, cert_ptr, a1) & 0xFFFFFFFFULL;
    if (op == CPC_OP_BV_ZERO_EXT) {
      return cpc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, k << 1ULL);
    }
    if (op == CPC_OP_BV_SIGN_EXT) {
      return cpc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, (k << 1ULL) | 1ULL);
    }
    if (op == CPC_OP_BV_REPEAT) {
      if (k == 1ULL) {
        if (bvp_nid != bx) { return 0ULL; }
        return 1ULL;
      }
      return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_REPLICATE, w, bx, k);
    }
    if (w == 0ULL) { return 0ULL; }
    u64 rem = k % w;
    if (rem == 0ULL) {
      if (bvp_nid == bx) { return 1ULL; }
    }
    if (op == CPC_OP_BV_ROT_LEFT) {
      if (cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ROTL, w, bx, rem) == 1ULL) {
        return 1ULL;
      }
      return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ROTL, w, bx, k);
    }
    if (cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ROTR, w, bx, rem) == 1ULL) { return 1ULL; }
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ROTR, w, bx, k);
  }
  if (ar != CPC_AR_POOLED) { return 0ULL; }
  if (op == CPC_OP_BV_EXTRACT) {
    if (a1 != 3u) { return 0ULL; }
    u64 pool_base = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
    u32 c_lo = cpc_rd_u32(pool_base, (u64)a0 + 1ULL);
    u32 c_x = cpc_rd_u32(pool_base, (u64)a0 + 2ULL);
    u64 lo = cpc_node_nat_lit(in0_ptr, cert_ptr, c_lo);
    if (lo >= CPC_BIG_NAT) { return 0ULL; }
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)c_x * 4ULL);
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EXTRACT, w, lo, bx);
  }
  if (op == CPC_OP_BV_AND) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_AND);
  }
  if (op == CPC_OP_BV_OR) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_OR);
  }
  if (op == CPC_OP_BV_XOR) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_XOR);
  }
  if (op == CPC_OP_BV_ADD) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_ADD);
  }
  if (op == CPC_OP_BV_MUL) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_MUL);
  }
  if (op == CPC_OP_BV_CONCAT) {
    return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_APPEND);
  }
  return 0ULL;
}

u64 cpc_bvp_check_int_slt(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                          u64 cmp_nid, u32 t0, u32 t1) {
  u64 fx = cpc_bvp_get_arg(prog_ptr, cmp_nid, (u64)BV_OP_ULT, 1ULL, 0ULL);
  if (fx >= cpc_aux_rd32(prog_ptr, 12ULL)) { return 0ULL; }
  u64 fy = cpc_bvp_get_arg(prog_ptr, cmp_nid, (u64)BV_OP_ULT, 1ULL, 1ULL);
  if (fy >= cpc_aux_rd32(prog_ptr, 12ULL)) { return 0ULL; }
  u64 w = cpc_aux_rd32(prog_ptr, cpc_bvp_node_off(prog_ptr, fx) + 4ULL);
  u64 b0 = cpc_bvp_get_arg(prog_ptr, fx, (u64)BV_OP_XOR, w, 0ULL);
  u64 im0 = cpc_bvp_get_arg(prog_ptr, fx, (u64)BV_OP_XOR, w, 1ULL);
  u64 b1 = cpc_bvp_get_arg(prog_ptr, fy, (u64)BV_OP_XOR, w, 0ULL);
  u64 im1 = cpc_bvp_get_arg(prog_ptr, fy, (u64)BV_OP_XOR, w, 1ULL);
  if (cpc_bvp_check_const_special(prog_ptr, im0, w, 1ULL) == 0ULL) { return 0ULL; }
  if (cpc_bvp_check_const_special(prog_ptr, im1, w, 1ULL) == 0ULL) { return 0ULL; }
  if (cpc_bvp_check_int_proj(work_ptr, prog_ptr, tmap_ptr, t0, b0, (w << 1ULL) | 1ULL) == 0ULL) {
    return 0ULL;
  }
  return cpc_bvp_check_int_proj(work_ptr, prog_ptr, tmap_ptr, t1, b1, (w << 1ULL) | 1ULL);
}

u64 cpc_bvp_check_int_cmp(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr, u32 tid, u64 bvp_nid) {
  const CpcState *st = (const CpcState *)work_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(st->in0_ptr, st->cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  if ((nr->op_ar >> 16u) != CPC_AR_INLINE2) { return 0ULL; }
  if (op == CPC_OP_EQ) {
    u64 lhs = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, 0ULL);
    if (lhs >= cpc_aux_rd32(prog_ptr, 12ULL)) { return 0ULL; }
    u64 rhs = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, 1ULL);
    if (rhs == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 w = cpc_aux_rd32(prog_ptr, cpc_bvp_node_off(prog_ptr, lhs) + 4ULL);
    if (cpc_bvp_check_int_proj(work_ptr, prog_ptr, tmap_ptr, a0, lhs, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    return cpc_bvp_check_int_proj(work_ptr, prog_ptr, tmap_ptr, a1, rhs, (w << 1ULL) | 1ULL);
  }
  if (op == CPC_OP_INT_LT) {
    return cpc_bvp_check_int_slt(work_ptr, prog_ptr, tmap_ptr, bvp_nid, a0, a1);
  }
  if (op == CPC_OP_INT_GT) {
    return cpc_bvp_check_int_slt(work_ptr, prog_ptr, tmap_ptr, bvp_nid, a1, a0);
  }
  if (op == CPC_OP_INT_LE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_check_int_slt(work_ptr, prog_ptr, tmap_ptr, cmp, a1, a0);
  }
  if (op == CPC_OP_INT_GE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_check_int_slt(work_ptr, prog_ptr, tmap_ptr, cmp, a0, a1);
  }
  return 0ULL;
}

u64 cpc_bvp_check_bool_core(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                            u64 vmap_ptr, u32 tid, u64 bvp_nid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  u64 vn = cpc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_GETLSBD, 1ULL, 0ULL);
  u64 slot = cpc_bvp_get_arg(prog_ptr, vn, (u64)BV_OP_VAR, 1ULL, 0ULL);
  if (slot < cpc_aux_rd32(prog_ptr, 8ULL)) {
    if (cpc_aux_rd32(vmap_ptr, slot * 4ULL) == (u64)tid) { return 1ULL; }
  }
  if (ar == CPC_AR_INLINE0) {
    if (op == CPC_OP_BOOL_TRUE) {
      return cpc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BCONST, 1ULL, 1ULL);
    }
    if (op == CPC_OP_BOOL_FALSE) {
      return cpc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BCONST, 1ULL, 0ULL);
    }
    return 0ULL;
  }
  if (ar == CPC_AR_INLINE1) {
    if (op == CPC_OP_PURIFY) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      if (bvp_nid != b0) { return 0ULL; }
      return 1ULL;
    }
    if (op == CPC_OP_NOT) {
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
      return cpc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, b0);
    }
    return 0ULL;
  }
  if (ar == CPC_AR_POOLED) {
    if (op == CPC_OP_ITE) {
      if (a1 != 3u) { return 0ULL; }
      u64 pool_base = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
      u32 c0 = cpc_rd_u32(pool_base, (u64)a0);
      u32 c1 = cpc_rd_u32(pool_base, (u64)a0 + 1ULL);
      u32 c2 = cpc_rd_u32(pool_base, (u64)a0 + 2ULL);
      u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)c0 * 4ULL);
      u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)c1 * 4ULL);
      u64 b2 = cpc_aux_rd32(tmap_ptr, (u64)c2 * 4ULL);
      if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
      if (b2 == (u64)CPC_NONE_ID) { return 0ULL; }
      if (cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ITE, 1ULL, b0, b1) == 0ULL) {
        return 0ULL;
      }
      if (cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_ITE, 1ULL, 2ULL) != b2) { return 0ULL; }
      return 1ULL;
    }
    if (op == CPC_OP_AND) {
      return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_GATE_AND);
    }
    if (op == CPC_OP_OR) {
      return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_GATE_OR);
    }
    if (op == CPC_OP_XOR) {
      return cpc_bvp_check_fold(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, (u64)BV_OP_GATE_XOR);
    }
    return 0ULL;
  }
  if (ar != CPC_AR_INLINE2) { return 0ULL; }
  if (op == CPC_OP_AND) {
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, b0, b1);
  }
  if (op == CPC_OP_OR) {
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_GATE_OR, 1ULL, b0, b1);
  }
  if (op == CPC_OP_XOR) {
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_GATE_XOR, 1ULL, b0, b1);
  }
  if (op == CPC_OP_IMPLIES) {
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (b1 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 nb0 = cpc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_GATE_OR, 1ULL, b1);
    return cpc_bvp_match_un(prog_ptr, nb0, (u64)BV_OP_BNOT, 1ULL, b0);
  }
  if (op == CPC_OP_EQ) {
    u64 sp0 = cpc_node_spack(in0_ptr, cert_ptr, a0);
    if (sp0 == CPC_SPACK_INT) {
      return cpc_bvp_check_int_cmp(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid);
    }
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (sp0 == CPC_SPACK_BOOL) {
      return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_GATE_BEQ, 1ULL, b0, b1);
    }
    if ((sp0 >> 32ULL) == CPC_SPACK_BV_TAG) {
      return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, b0, b1);
    }
    return 0ULL;
  }
  if (op == CPC_OP_DISTINCT) {
    u64 sp0 = cpc_node_spack(in0_ptr, cert_ptr, a0);
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (sp0 == CPC_SPACK_BOOL) {
      return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_GATE_XOR, 1ULL, b0, b1);
    }
    if ((sp0 >> 32ULL) == CPC_SPACK_BV_TAG) {
      u64 eq = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
      return cpc_bvp_match_bin(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, b0, b1);
    }
    return 0ULL;
  }
  if (op >= CPC_OP_INT_LE) {
    if (op <= CPC_OP_INT_GT) {
      return cpc_bvp_check_int_cmp(work_ptr, prog_ptr, tmap_ptr, tid, bvp_nid);
    }
  }
  return 0ULL;
}

u64 cpc_bvp_check_bv_slt_node(u64 prog_ptr, u64 cmp_nid, u64 w, u64 lhs, u64 rhs) {
  u64 fx = cpc_bvp_get_arg(prog_ptr, cmp_nid, (u64)BV_OP_ULT, 1ULL, 0ULL);
  u64 fy = cpc_bvp_get_arg(prog_ptr, cmp_nid, (u64)BV_OP_ULT, 1ULL, 1ULL);
  u64 im0 = cpc_bvp_match_l(prog_ptr, fx, (u64)BV_OP_XOR, w, lhs);
  u64 im1 = cpc_bvp_match_l(prog_ptr, fy, (u64)BV_OP_XOR, w, rhs);
  if (cpc_bvp_check_const_special(prog_ptr, im0, w, 1ULL) == 0ULL) { return 0ULL; }
  return cpc_bvp_check_const_special(prog_ptr, im1, w, 1ULL);
}

u64 cpc_bvp_check_bv_pred(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr, u32 tid, u64 bvp_nid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar == CPC_AR_INLINE1) {
    if (op != CPC_OP_BV_NEGO) { return 0ULL; }
    u64 w = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
    u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 im = cpc_bvp_match_l(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, b0);
    return cpc_bvp_check_const_special(prog_ptr, im, w, 1ULL);
  }
  if (ar != CPC_AR_INLINE2) { return 0ULL; }
  if (op < CPC_OP_BV_ULT) { return 0ULL; }
  if (op > CPC_OP_BV_SDIVO) { return 0ULL; }
  u64 w = cpc_node_spack(in0_ptr, cert_ptr, a0) & 0xFFFFFFFFULL;
  u64 b0 = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
  if (b0 == (u64)CPC_NONE_ID) { return 0ULL; }
  u64 b1 = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
  if (b1 == (u64)CPC_NONE_ID) { return 0ULL; }
  if (op == CPC_OP_BV_ULT) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b0, b1);
  }
  if (op == CPC_OP_BV_UGT) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b1, b0);
  }
  if (op == CPC_OP_BV_ULE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_match_bin(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, b1, b0);
  }
  if (op == CPC_OP_BV_UGE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_match_bin(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, b0, b1);
  }
  if (op == CPC_OP_BV_SLT) { return cpc_bvp_check_bv_slt_node(prog_ptr, bvp_nid, w, b0, b1); }
  if (op == CPC_OP_BV_SGT) { return cpc_bvp_check_bv_slt_node(prog_ptr, bvp_nid, w, b1, b0); }
  if (op == CPC_OP_BV_SLE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_check_bv_slt_node(prog_ptr, cmp, w, b1, b0);
  }
  if (op == CPC_OP_BV_SGE) {
    u64 cmp = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    return cpc_bvp_check_bv_slt_node(prog_ptr, cmp, w, b0, b1);
  }
  if (op == CPC_OP_BV_USUBO) {
    return cpc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b0, b1);
  }
  if (op == CPC_OP_BV_UADDO) {
    u64 s = cpc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b0);
    return cpc_bvp_match_bin(prog_ptr, s, (u64)BV_OP_ADD, w, b0, b1);
  }
  if (op == CPC_OP_BV_SADDO) {
    u64 g0 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    u64 g1 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    u64 sx = cpc_bvp_get_arg(prog_ptr, g0, (u64)BV_OP_GATE_BEQ, 1ULL, 0ULL);
    u64 sy = cpc_bvp_get_arg(prog_ptr, g0, (u64)BV_OP_GATE_BEQ, 1ULL, 1ULL);
    u64 sx2 = cpc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 0ULL);
    u64 sr = cpc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 1ULL);
    if (cpc_bvp_match_bin(prog_ptr, sx, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_bvp_match_bin(prog_ptr, sy, (u64)BV_OP_GETLSBD, 1ULL, b1, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_bvp_match_bin(prog_ptr, sx2, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    u64 res = cpc_bvp_match_r(prog_ptr, sr, (u64)BV_OP_GETLSBD, 1ULL, w - 1ULL);
    return cpc_bvp_match_bin(prog_ptr, res, (u64)BV_OP_ADD, w, b0, b1);
  }
  if (op == CPC_OP_BV_SSUBO) {
    u64 g0 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    u64 g1 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    u64 sx = cpc_bvp_get_arg(prog_ptr, g0, (u64)BV_OP_GATE_XOR, 1ULL, 0ULL);
    u64 sy = cpc_bvp_get_arg(prog_ptr, g0, (u64)BV_OP_GATE_XOR, 1ULL, 1ULL);
    u64 sx2 = cpc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 0ULL);
    u64 sr = cpc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 1ULL);
    if (cpc_bvp_match_bin(prog_ptr, sx, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_bvp_match_bin(prog_ptr, sy, (u64)BV_OP_GETLSBD, 1ULL, b1, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_bvp_match_bin(prog_ptr, sx2, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    u64 res = cpc_bvp_match_r(prog_ptr, sr, (u64)BV_OP_GETLSBD, 1ULL, w - 1ULL);
    u64 ny = cpc_bvp_match_l(prog_ptr, res, (u64)BV_OP_ADD, w, b0);
    return cpc_bvp_check_neg(prog_ptr, ny, w, b1);
  }
  if (op == CPC_OP_BV_UMULO) {
    u64 eq = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    u64 hi = cpc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 rhs = cpc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 1ULL);
    u64 prod = cpc_bvp_match_l(prog_ptr, hi, (u64)BV_OP_EXTRACT, w, w);
    u64 ex = cpc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 0ULL);
    if (ex == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 ey = cpc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 1ULL);
    if (ey == (u64)CPC_NONE_ID) { return 0ULL; }
    if (cpc_bvp_check_ext(prog_ptr, ex, w, b0, w << 1ULL) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_ext(prog_ptr, ey, w, b1, w << 1ULL) == 0ULL) { return 0ULL; }
    return cpc_bvp_check_u32_const(prog_ptr, rhs, w, 0ULL);
  }
  if (op == CPC_OP_BV_SMULO) {
    u64 eq = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    u64 hi = cpc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 rhs = cpc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 1ULL);
    u64 prod = cpc_bvp_match_l(prog_ptr, hi, (u64)BV_OP_EXTRACT, w, w);
    u64 ex = cpc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 0ULL);
    if (ex == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 ey = cpc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 1ULL);
    if (ey == (u64)CPC_NONE_ID) { return 0ULL; }
    if (cpc_bvp_check_ext(prog_ptr, ex, w, b0, (w << 1ULL) | 1ULL) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_ext(prog_ptr, ey, w, b1, (w << 1ULL) | 1ULL) == 0ULL) { return 0ULL; }
    if (w == 1ULL) {
      return cpc_bvp_match_bin(prog_ptr, rhs, (u64)BV_OP_EXTRACT, 1ULL, 0ULL, prod);
    }
    u64 lmsb = cpc_bvp_match_r(prog_ptr, rhs, (u64)BV_OP_REPLICATE, w, w);
    return cpc_bvp_match_bin(prog_ptr, lmsb, (u64)BV_OP_EXTRACT, 1ULL, w - 1ULL, prod);
  }
  if (op == CPC_OP_BV_SDIVO) {
    u64 e1 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    u64 e2 = cpc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    u64 im = cpc_bvp_match_l(prog_ptr, e1, (u64)BV_OP_EQ, 1ULL, b0);
    u64 ao = cpc_bvp_match_l(prog_ptr, e2, (u64)BV_OP_EQ, 1ULL, b1);
    if (cpc_bvp_check_const_special(prog_ptr, im, w, 1ULL) == 0ULL) { return 0ULL; }
    return cpc_bvp_check_const_special(prog_ptr, ao, w, 0ULL);
  }
  return 0ULL;
}

u64 cpc_bvp_check_sdiv_branch(u64 prog_ptr, u64 br, u64 a, u64 b, u64 z, u64 w_and_neg) {
  u64 w = w_and_neg >> 1ULL;
  u64 neg = w_and_neg & 1ULL;
  u64 cond = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z0 = cpc_bvp_match_l(prog_ptr, cond, (u64)BV_OP_EQ, 1ULL, b);
  u64 zval = cpc_bvp_match_l(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, z);
  u64 qval = cpc_bvp_match_l(prog_ptr, bf, (u64)BV_OP_EQ, 1ULL, z);
  if (cpc_bvp_check_u32_const(prog_ptr, z0, w, 0ULL) == 0ULL) { return 0ULL; }
  if (neg == 0ULL) {
    if (cpc_bvp_check_const_special(prog_ptr, zval, w, 0ULL) == 0ULL) { return 0ULL; }
    return cpc_bvp_match_bin(prog_ptr, qval, (u64)BV_OP_UDIV, w, a, b);
  }
  if (cpc_bvp_check_u32_const(prog_ptr, zval, w, 1ULL) == 0ULL) { return 0ULL; }
  u64 nq = cpc_bvp_get_arg(prog_ptr, qval, (u64)BV_OP_ADD, w, 0ULL);
  u64 qraw = cpc_bvp_get_arg(prog_ptr, nq, (u64)BV_OP_NOT, w, 0ULL);
  if (cpc_bvp_check_neg(prog_ptr, qval, w, qraw) == 0ULL) { return 0ULL; }
  return cpc_bvp_match_bin(prog_ptr, qraw, (u64)BV_OP_UDIV, w, a, b);
}

u64 cpc_bvp_check_smod_branch(u64 prog_ptr, u64 br, u64 u, u64 y, u64 z, u64 w_and_sub) {
  u64 w = w_and_sub >> 1ULL;
  u64 is_sub = w_and_sub & 1ULL;
  u64 cond = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = cpc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z0 = cpc_bvp_match_l(prog_ptr, cond, (u64)BV_OP_EQ, 1ULL, u);
  if (cpc_bvp_check_u32_const(prog_ptr, z0, w, 0ULL) == 0ULL) { return 0ULL; }
  if (cpc_bvp_match_bin(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, z, u) == 0ULL) { return 0ULL; }
  u64 rhs = cpc_bvp_match_l(prog_ptr, bf, (u64)BV_OP_EQ, 1ULL, z);
  if (is_sub == 0ULL) { return cpc_bvp_match_bin(prog_ptr, rhs, (u64)BV_OP_ADD, w, u, y); }
  u64 nu = cpc_bvp_match_l(prog_ptr, rhs, (u64)BV_OP_ADD, w, y);
  return cpc_bvp_check_neg(prog_ptr, nu, w, u);
}

u64 cpc_bvp_check_signed_div_conj(u64 prog_ptr, u64 cj, u64 x, u64 y, u64 z, u64 w_and_kind) {
  u64 w = w_and_kind >> 2ULL;
  u64 kind = w_and_kind & 3ULL;
  if (w == 0ULL) { return 0ULL; }
  u64 sx = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL);
  if (cpc_bvp_match_bin(prog_ptr, sx, (u64)BV_OP_GETLSBD, 1ULL, x, w - 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 sy1 = cpc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 b_tt = cpc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 b_tf = cpc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 sy2 = cpc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 b_ft = cpc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 b_ff = cpc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 2ULL);
  if (cpc_bvp_match_bin(prog_ptr, sy1, (u64)BV_OP_GETLSBD, 1ULL, y, w - 1ULL) == 0ULL) {
    return 0ULL;
  }
  if (cpc_bvp_match_bin(prog_ptr, sy2, (u64)BV_OP_GETLSBD, 1ULL, y, w - 1ULL) == 0ULL) {
    return 0ULL;
  }
  if (kind == 0ULL) {
    u64 ttc = cpc_bvp_get_arg(prog_ptr, b_tt, (u64)BV_OP_ITE, 1ULL, 0ULL);
    u64 ttf = cpc_bvp_get_arg(prog_ptr, b_tt, (u64)BV_OP_ITE, 1ULL, 2ULL);
    u64 ny = cpc_bvp_get_arg(prog_ptr, ttc, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 u_tt = cpc_bvp_match_l(prog_ptr, ttf, (u64)BV_OP_EQ, 1ULL, z);
    u64 nx = cpc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UDIV, w, 0ULL);
    if (cpc_bvp_check_neg(prog_ptr, nx, w, x) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_neg(prog_ptr, ny, w, y) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_sdiv_branch(prog_ptr, b_ff, x, y, z, w << 1ULL) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_sdiv_branch(prog_ptr, b_ft, x, ny, z, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (cpc_bvp_check_sdiv_branch(prog_ptr, b_tf, nx, y, z, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    return cpc_bvp_check_sdiv_branch(prog_ptr, b_tt, nx, ny, z, w << 1ULL);
  }
  u64 n_utt = cpc_bvp_match_l(prog_ptr, b_tt, (u64)BV_OP_EQ, 1ULL, z);
  u64 n_utt0 = cpc_bvp_get_arg(prog_ptr, n_utt, (u64)BV_OP_ADD, w, 0ULL);
  u64 u_tt = cpc_bvp_get_arg(prog_ptr, n_utt0, (u64)BV_OP_NOT, w, 0ULL);
  u64 nx = cpc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UMOD, w, 0ULL);
  u64 ny = cpc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UMOD, w, 1ULL);
  if (cpc_bvp_check_neg(prog_ptr, nx, w, x) == 0ULL) { return 0ULL; }
  if (cpc_bvp_check_neg(prog_ptr, ny, w, y) == 0ULL) { return 0ULL; }
  if (cpc_bvp_check_neg(prog_ptr, n_utt, w, u_tt) == 0ULL) { return 0ULL; }
  u64 u_ff = cpc_bvp_match_l(prog_ptr, b_ff, (u64)BV_OP_EQ, 1ULL, z);
  if (cpc_bvp_match_bin(prog_ptr, u_ff, (u64)BV_OP_UMOD, w, x, y) == 0ULL) { return 0ULL; }
  if (kind == 1ULL) {
    u64 u_ft = cpc_bvp_match_l(prog_ptr, b_ft, (u64)BV_OP_EQ, 1ULL, z);
    u64 n_utf = cpc_bvp_match_l(prog_ptr, b_tf, (u64)BV_OP_EQ, 1ULL, z);
    u64 n_utf0 = cpc_bvp_get_arg(prog_ptr, n_utf, (u64)BV_OP_ADD, w, 0ULL);
    u64 u_tf = cpc_bvp_get_arg(prog_ptr, n_utf0, (u64)BV_OP_NOT, w, 0ULL);
    if (cpc_bvp_match_bin(prog_ptr, u_ft, (u64)BV_OP_UMOD, w, x, ny) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_neg(prog_ptr, n_utf, w, u_tf) == 0ULL) { return 0ULL; }
    return cpc_bvp_match_bin(prog_ptr, u_tf, (u64)BV_OP_UMOD, w, nx, y);
  }
  if (kind == 2ULL) {
    u64 ftc = cpc_bvp_get_arg(prog_ptr, b_ft, (u64)BV_OP_ITE, 1ULL, 0ULL);
    u64 u_ft = cpc_bvp_get_arg(prog_ptr, ftc, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 tfc = cpc_bvp_get_arg(prog_ptr, b_tf, (u64)BV_OP_ITE, 1ULL, 0ULL);
    u64 u_tf = cpc_bvp_get_arg(prog_ptr, tfc, (u64)BV_OP_EQ, 1ULL, 0ULL);
    if (cpc_bvp_match_bin(prog_ptr, u_ft, (u64)BV_OP_UMOD, w, x, ny) == 0ULL) { return 0ULL; }
    if (cpc_bvp_match_bin(prog_ptr, u_tf, (u64)BV_OP_UMOD, w, nx, y) == 0ULL) { return 0ULL; }
    if (cpc_bvp_check_smod_branch(prog_ptr, b_ft, u_ft, y, z, w << 1ULL) == 0ULL) { return 0ULL; }
    return cpc_bvp_check_smod_branch(prog_ptr, b_tf, u_tf, y, z, (w << 1ULL) | 1ULL);
  }
  return 0ULL;
}

u64 cpc_bvp_extract_def_z(u64 prog_ptr, u64 cj) {
  u64 gl = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 0ULL);
  if (gl != (u64)CPC_NONE_ID) {
    return cpc_bvp_match_r(prog_ptr, gl, (u64)BV_OP_GETLSBD, 1ULL, 0ULL);
  }
  u64 bt = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 z1 = cpc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, 0ULL);
  if (z1 != (u64)CPC_NONE_ID) { return z1; }
  u64 bf = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 ff = cpc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z2 = cpc_bvp_get_arg(prog_ptr, ff, (u64)BV_OP_EQ, 1ULL, 0ULL);
  if (z2 != (u64)CPC_NONE_ID) { return z2; }
  u64 fbt = cpc_bvp_get_arg(prog_ptr, ff, (u64)BV_OP_ITE, 1ULL, 1ULL);
  return cpc_bvp_get_arg(prog_ptr, fbt, (u64)BV_OP_EQ, 1ULL, 0ULL);
}

u64 cpc_bvp_check_def_conj(u64 work_ptr, u64 prog_ptr, u64 tmap_ptr,
                           u64 vmap_ptr, u64 cj, u64 n_tmap) {
  u64 z = cpc_bvp_extract_def_z(prog_ptr, cj);
  if (z >= cpc_aux_rd32(prog_ptr, 12ULL)) { return 0ULL; }
  u64 zo = cpc_bvp_node_off(prog_ptr, z);
  if (cpc_aux_rd32(prog_ptr, zo) != (u64)BV_OP_VAR) { return 0ULL; }
  u64 slot = cpc_aux_rd32(prog_ptr, zo + 8ULL);
  if (slot >= cpc_aux_rd32(prog_ptr, 8ULL)) { return 0ULL; }
  u64 tid64 = cpc_aux_rd32(vmap_ptr, slot * 4ULL);
  if (tid64 >= n_tmap) { return 0ULL; }
  if (cpc_aux_rd32(tmap_ptr, tid64 * 4ULL) != z) { return 0ULL; }
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u32 tid = (u32)tid64;
  u64 sp = cpc_node_spack(in0_ptr, cert_ptr, tid);
  if ((sp >> 32ULL) != CPC_SPACK_BV_TAG) { return 0ULL; }
  u64 w = sp & 0xFFFFFFFFULL;
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 a0 = nr->a0;
  u32 a1 = nr->a1;
  u32 op = nr->op_ar & 0xFFFFu;
  u32 ar = nr->op_ar >> 16u;
  if (ar == CPC_AR_POOLED) {
    if (op != CPC_OP_ITE) { return 0ULL; }
    if (a1 != 3u) { return 0ULL; }
    u64 pool_base = cpc_node_pool_base(in0_ptr, cert_ptr, tid);
    u32 c0 = cpc_rd_u32(pool_base, (u64)a0);
    u32 c1 = cpc_rd_u32(pool_base, (u64)a0 + 1ULL);
    u32 c2 = cpc_rd_u32(pool_base, (u64)a0 + 2ULL);
    u64 bc = cpc_aux_rd32(tmap_ptr, (u64)c0 * 4ULL);
    u64 bt = cpc_aux_rd32(tmap_ptr, (u64)c1 * 4ULL);
    u64 be = cpc_aux_rd32(tmap_ptr, (u64)c2 * 4ULL);
    if (cpc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, bc) == 0ULL) { return 0ULL; }
    u64 cjt = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL);
    if (cpc_bvp_match_bin(prog_ptr, cjt, (u64)BV_OP_EQ, 1ULL, z, bt) == 0ULL) { return 0ULL; }
    u64 cje = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL);
    return cpc_bvp_match_bin(prog_ptr, cje, (u64)BV_OP_EQ, 1ULL, z, be);
  }
  if (ar != CPC_AR_INLINE2) { return 0ULL; }
  if (op == CPC_OP_BV_UDIV) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 by = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (by == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_sdiv_branch(prog_ptr, cj, bx, by, z, w << 1ULL);
  }
  if (op == CPC_OP_BV_COMP) {
    if (w != 1ULL) { return 0ULL; }
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 by = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (by == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 gl = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 0ULL);
    u64 eq = cpc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 1ULL);
    if (cpc_bvp_match_bin(prog_ptr, gl, (u64)BV_OP_GETLSBD, 1ULL, z, 0ULL) == 0ULL) { return 0ULL; }
    return cpc_bvp_match_bin(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, bx, by);
  }
  if (op == CPC_OP_BV_SDIV) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 by = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (by == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, w << 2ULL);
  }
  if (op == CPC_OP_BV_SREM) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 by = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (by == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, (w << 2ULL) | 1ULL);
  }
  if (op == CPC_OP_BV_SMOD) {
    u64 bx = cpc_aux_rd32(tmap_ptr, (u64)a0 * 4ULL);
    if (bx == (u64)CPC_NONE_ID) { return 0ULL; }
    u64 by = cpc_aux_rd32(tmap_ptr, (u64)a1 * 4ULL);
    if (by == (u64)CPC_NONE_ID) { return 0ULL; }
    return cpc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, (w << 2ULL) | 2ULL);
  }
  return 0ULL;
}

u64 cpc_bvp_justify_conj(u64 work_ptr, u64 step_ptr, u64 prog_ptr, u64 tail_ptr, u64 cj) {
  if (cj == (u64)CPC_NONE_ID) { return 0ULL; }
  if (cpc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_BCONST, 1ULL, 1ULL) == 1ULL) { return 1ULL; }
  const CpcState *st = (const CpcState *)work_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u64 n_vmap = cpc_aux_rd32(tail_ptr, 0ULL);
  u64 n_tmap = cpc_aux_rd32(tail_ptr, 4ULL);
  u64 vmap_ptr = tail_ptr + 16ULL;
  u64 tmap_ptr = vmap_ptr + n_vmap * 4ULL;
  u64 concl = (u64)sh->concl;
  if (concl < n_tmap) {
    u64 bc = cpc_aux_rd32(tmap_ptr, concl * 4ULL);
    if (cpc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_BNOT, 1ULL, bc) == 1ULL) {
      return 1ULL;
    }
  }
  u64 np = (u64)sh->n_prem;
  const u32 *facts = (const u32 *)(work_ptr + st->fact_off);
  u64 p = 0ULL;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + p);
    u64 ftid = (u64)facts[pid];
    if (ftid < n_tmap) {
      if (cpc_aux_rd32(tmap_ptr, ftid * 4ULL) == cj) { return 1ULL; }
    }
    p = p + 1ULL;
  }
  return cpc_bvp_check_def_conj(work_ptr, prog_ptr, tmap_ptr, vmap_ptr, cj, n_tmap);
}

u64 cpc_bv_lower_verify(u64 work_ptr, u64 step_ptr, u64 prog_ptr, u64 tail_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 total_nodes = (u64)st->total_nodes;
  u64 n_vars = cpc_aux_rd32(prog_ptr, 8ULL);
  u64 n_bnodes = cpc_aux_rd32(prog_ptr, 12ULL);
  u64 root = cpc_aux_rd32(prog_ptr, 20ULL);
  u64 n_vmap = cpc_aux_rd32(tail_ptr, 0ULL);
  u64 n_tmap = cpc_aux_rd32(tail_ptr, 4ULL);
  if (n_vmap != n_vars) { return 0ULL; }
  if (n_tmap > total_nodes) { return 0ULL; }
  u64 vmap_ptr = tail_ptr + 16ULL;
  u64 tmap_ptr = vmap_ptr + n_vmap * 4ULL;
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 bv_idx = cpc_aux_rd32(prog_ptr, 32ULL + v * 8ULL);
    u64 vw = cpc_aux_rd32(prog_ptr, 32ULL + v * 8ULL + 4ULL);
    u64 vtid = cpc_aux_rd32(vmap_ptr, v * 4ULL);
    if (bv_idx != v) { return 0ULL; }
    if (vtid >= total_nodes) { return 0ULL; }
    u64 vsp = cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid);
    if ((vsp >> 32ULL) == CPC_SPACK_BV_TAG) {
      if ((vsp & 0xFFFFFFFFULL) != vw) { return 0ULL; }
    } else {
      if (vsp != CPC_SPACK_BOOL) { return 0ULL; }
      if (vw != 1ULL) { return 0ULL; }
    }
    v = v + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n_tmap) {
    u64 bn = cpc_aux_rd32(tmap_ptr, i * 4ULL);
    if (bn != (u64)CPC_NONE_ID) {
      if (bn >= n_bnodes) { return 0ULL; }
      u64 sp = cpc_node_spack(in0_ptr, cert_ptr, (u32)i);
      if ((sp >> 32ULL) == CPC_SPACK_BV_TAG) {
        if (cpc_bvp_check_bv_simple(work_ptr, prog_ptr, tmap_ptr, vmap_ptr, (u32)i, bn) == 0ULL) {
          if (cpc_bvp_check_bv_ext(work_ptr, prog_ptr, tmap_ptr, (u32)i, bn) == 0ULL) {
            return 0ULL;
          }
        }
      } else {
        if (sp != CPC_SPACK_BOOL) { return 0ULL; }
        if (cpc_bvp_check_bool_core(work_ptr, prog_ptr, tmap_ptr, vmap_ptr, (u32)i, bn) == 0ULL) {
          if (cpc_bvp_check_bv_pred(work_ptr, prog_ptr, tmap_ptr, (u32)i, bn) == 0ULL) {
            return 0ULL;
          }
        }
      }
    }
    i = i + 1ULL;
  }
  u64 cur = root;
  u64 budget = n_bnodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 lhs = cpc_bvp_get_arg(prog_ptr, cur, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    if (lhs == (u64)CPC_NONE_ID) {
      return cpc_bvp_justify_conj(work_ptr, step_ptr, prog_ptr, tail_ptr, cur);
    }
    u64 rhs = cpc_bvp_get_arg(prog_ptr, cur, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    if (cpc_bvp_justify_conj(work_ptr, step_ptr, prog_ptr, tail_ptr, rhs) == 0ULL) {
      return 0ULL;
    }
    cur = lhs;
  }
  return 0ULL;
}

u64 cpc_check_sub_art(u64 work_ptr, u64 step_ptr) {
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
  if (opc != CPC_STEP_SUB_ART) { return 0ULL; }
  if (flags != 0u) { return 0ULL; }
  if (na != 2u) { return 0ULL; }
  if (sh->concl >= st->total_nodes) { return 0ULL; }
  u64 aidx = 4ULL + (u64)np;
  u64 prog_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 prog_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  if (prog_off > aux_bytes) { return 0ULL; }
  if (prog_len > aux_bytes - prog_off) { return 0ULL; }
  u64 tail_off = (prog_off + prog_len + 7ULL) & ~7ULL;
  if (tail_off > aux_bytes) { return 0ULL; }
  if (16ULL > aux_bytes - tail_off) { return 0ULL; }
  u64 prog_ptr = aux_base + prog_off;
  u64 tail_ptr = aux_base + tail_off;
  if (prog_ptr == 0ULL) { return 0ULL; }
  u64 n_vmap = cpc_aux_rd32(tail_ptr, 0ULL);
  u64 n_tmap = cpc_aux_rd32(tail_ptr, 4ULL);
  u64 lrat_off = cpc_aux_rd32(tail_ptr, 8ULL);
  u64 lrat_len = cpc_aux_rd32(tail_ptr, 12ULL);
  if (n_vmap > CPC_ART_MAX_COUNT) { return 0ULL; }
  if (n_tmap > (u64)st->total_nodes) { return 0ULL; }
  if (16ULL + (n_vmap + n_tmap) * 4ULL > aux_bytes - tail_off) { return 0ULL; }
  if (lrat_off > aux_bytes) { return 0ULL; }
  if (lrat_len > aux_bytes - lrat_off) { return 0ULL; }
  if (!bv_validate(prog_ptr, prog_len)) { return 0ULL; }
  if (cpc_bv_lower_verify(work_ptr, step_ptr, prog_ptr, tail_ptr) == 0ULL) { return 0ULL; }
  u64 scr_ptr = work_ptr + st->scratch_off;
  u64 work_cap = st->work_len - st->scratch_off;
  if (work_cap > 0x80000000ULL) { work_cap = 0x80000000ULL; }
  u64 pad = (8ULL - (scr_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + (u64)BV_HDR_BYTES) { return 0ULL; }
  u64 work_base = scr_ptr + pad;
  u64 avail = work_cap - pad;
  if (!bv_init_workspace(work_base, work_base, avail, prog_ptr)) { return 0ULL; }
  if (!bv_eval_program(work_base)) { return 0ULL; }
  BVHdr *h = (BVHdr *)work_base;
  u32 root_lit = ((u32 *)h->slice_off_ptr)[h->root_node];
  if (root_lit == 0u) { return 1ULL; }
  if (root_lit == 1u) { return 0ULL; }
  h->marks_ptr = h->aig_ptr + ((u64)h->aig_len << 3ULL);
  if (h->marks_ptr > h->work_end) { return 0ULL; }
  if ((u64)h->aig_len > h->work_end - h->marks_ptr) { return 0ULL; }
  bv_coi_mark(work_base, root_lit);
  if (!bv_dimacs_write(work_base, root_lit)) { return 0ULL; }
  u64 dstart = h->dimacs_start;
  u64 dlen = (u64)h->dimacs_len;
  u64 kcap = dstart - work_base;
  u64 lrat_ptr = aux_base + lrat_off;
  return lrat_check_bytes(dstart, dlen, lrat_ptr, lrat_len, work_base, kcap);
}
"

theorem cpcSubArtFns_wf : ∀ f ∈ cpc_sub_art_fns, f.Wf :=
  fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
