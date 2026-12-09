/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Sundance.Check.Validate
import LeanQbe.T.Examples.Sundance.Check.Header
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.Examples.Sundance.Check.Header
meta import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Sundance Standalone `StepOp.subArt` (`0x0088`) General 47-Op BV Checker (`Check/SubArt.lean`)

Zero-recursion, `<= 6`-arg C0 checker for `StepOp.subArt` (`0x0088`, `flags = 0`, `na = 2`):
- Routes STRICTLY by `SC_STEP_SUB_ART` (`0x0088`, `flags = 0`), NEVER by `"BVP1"` magic sniffing.
- `sc_bv_lower_verify` checks 1-to-1 structural equivalence between `PROB`'s 47-op BV DAG
  (`0x0040..0x006E`, plus Core Bool/Eq/Distinct/ITE/Purify/SymRef/BVLit and `ArithBvConv`
  `intToBv`/`ubvToInt`/`sbvToInt`/`bvSize` integer comparisons) and the 32-bit `BVP1(32)`
  program, plus O(1) verification of definitional conjuncts (`bv_ite`, `bvudiv`, `bvcomp`,
  `bvsdiv`, `bvsrem`, `bvsmod`).
- `sc_check_sub_art` invokes already-verified `bbCoreFns` (`bv_validate`, `bv_init_workspace`,
  `bv_eval_program`, `bv_coi_mark`, `bv_dimacs_write`) and already-verified `lrat_check_bytes`
  with zero duplicated bitblasting or LRAT logic.
- Exposes closed acyclic `subArtStandaloneModule` (`lratBytesFns ++ bbCoreFns ++ Validate.fns ++
  sub_art_fns`) for standalone verification and execution without touching `Check/Full.lean`.

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.SubArt

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! sub_art "
#include \"sundance_check_internal.h\"
#include \"bitblast_internal.h\"

#define SC_OP_BV_NAND   0x0046ULL
#define SC_OP_BV_NOR    0x0047ULL
#define SC_OP_BV_XNOR   0x0048ULL
#define SC_OP_BV_UDIV   0x004CULL
#define SC_OP_BV_UREM   0x004DULL
#define SC_OP_BV_SDIV   0x004EULL
#define SC_OP_BV_SREM   0x004FULL
#define SC_OP_BV_SMOD   0x0050ULL
#define SC_OP_BV_SHL    0x0051ULL
#define SC_OP_BV_LSHR   0x0052ULL
#define SC_OP_BV_ULE    0x005DULL
#define SC_OP_BV_UGT    0x005EULL
#define SC_OP_BV_UGE    0x005FULL
#define SC_OP_BV_SLT    0x0060ULL
#define SC_OP_BV_SLE    0x0061ULL
#define SC_OP_BV_SGT    0x0062ULL
#define SC_OP_BV_SGE    0x0063ULL
#define SC_OP_BV_UADDO  0x0064ULL
#define SC_OP_BV_SADDO  0x0065ULL
#define SC_OP_BV_UMULO  0x0066ULL
#define SC_OP_BV_SMULO  0x0067ULL
#define SC_OP_BV_USUBO  0x0068ULL
#define SC_OP_BV_SSUBO  0x0069ULL

extern u64 sc_align8(u64 n);
extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_rd64(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx);
extern u64 sc_read_nat_lit(u64 prob_ptr, u64 sort_off, u64 node_off,
                           u64 lit_off, u64 n_lit, u64 tid);
extern u64 sc_check_prob_typed(u64 prob_ptr, u64 upto);

extern bool bv_validate(u64 prog_ptr, u64 prog_len);
extern bool bv_init_workspace(u64 h, u64 work_base, u64 avail, u64 prog_ptr);
extern bool bv_eval_program(u64 h);
extern void bv_coi_mark(u64 h, u32 root);
extern bool bv_dimacs_write(u64 h, u32 root);
extern u64 lrat_check_bytes(u64 cnf_ptr, u64 cnf_len, u64 prf_ptr, u64 prf_len,
                            u64 work_ptr, u64 work_len);

u64 sc_bvp_node_off(u64 prog_ptr, u64 nid) {
  u64 nv = sc_rd32(prog_ptr, 8ULL);
  u64 nc = sc_rd32(prog_ptr, 16ULL);
  return 32ULL + nv * 8ULL + nc * 4ULL + nid * 20ULL;
}

u64 sc_bvp_get_arg(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 field) {
  if (nid >= sc_rd32(prog_ptr, 12ULL)) { return SC_NONE_ID; }
  u64 off = sc_bvp_node_off(prog_ptr, nid);
  if (sc_rd32(prog_ptr, off) != op || sc_rd32(prog_ptr, off + 4ULL) != w) {
    return SC_NONE_ID;
  }
  return sc_rd32(prog_ptr, off + (2ULL + field) * 4ULL);
}

u64 sc_bvp_match_l(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 want_a) {
  if (want_a == SC_NONE_ID) { return SC_NONE_ID; }
  if (sc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL) != want_a) { return SC_NONE_ID; }
  return sc_bvp_get_arg(prog_ptr, nid, op, w, 1ULL);
}

u64 sc_bvp_match_r(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 want_b) {
  if (want_b == SC_NONE_ID) { return SC_NONE_ID; }
  if (sc_bvp_get_arg(prog_ptr, nid, op, w, 1ULL) != want_b) { return SC_NONE_ID; }
  return sc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL);
}

u64 sc_bvp_match_un(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 a) {
  if (a == SC_NONE_ID) { return 0ULL; }
  return (sc_bvp_get_arg(prog_ptr, nid, op, w, 0ULL) == a) ? 1ULL : 0ULL;
}

u64 sc_bvp_match_bin(u64 prog_ptr, u64 nid, u64 op, u64 w, u64 a, u64 b) {
  if (b == SC_NONE_ID) { return 0ULL; }
  return (sc_bvp_match_l(prog_ptr, nid, op, w, a) == b) ? 1ULL : 0ULL;
}

u64 sc_bvp_check_const01(u64 prog_ptr, u64 nid, u64 w, u64 is_one) {
  if (w == 0ULL) { return 0ULL; }
  u64 cw_off = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_CONST, w, 0ULL);
  if (cw_off == SC_NONE_ID) { return 0ULL; }
  u64 cw_base = 32ULL + sc_rd32(prog_ptr, 8ULL) * 8ULL;
  u64 nw = (w + 31ULL) >> 5ULL;
  u64 rem = w & 31ULL;
  u64 j = 0ULL;
  while (j < nw) {
    u64 got = sc_rd32(prog_ptr, cw_base + (cw_off + j) * 4ULL);
    if (j + 1ULL == nw && rem != 0ULL) { got = got & ((1ULL << rem) - 1ULL); }
    u64 want = (j == 0ULL && is_one == 1ULL) ? 1ULL : 0ULL;
    if (got != want) { return 0ULL; }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_bvp_check_const_special(u64 prog_ptr, u64 nid, u64 w, u64 is_intmin) {
  if (w == 0ULL) { return 0ULL; }
  if (is_intmin == 0ULL) {
    u64 z = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_NOT, w, 0ULL);
    if (z == SC_NONE_ID) { return 0ULL; }
    return sc_bvp_check_const01(prog_ptr, z, w, 0ULL);
  }
  if (w == 1ULL) { return sc_bvp_check_const01(prog_ptr, nid, 1ULL, 1ULL); }
  u64 hi = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_APPEND, w, 0ULL);
  u64 lo = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_APPEND, w, 1ULL);
  if (hi == SC_NONE_ID || lo == SC_NONE_ID) { return 0ULL; }
  if (sc_bvp_check_const01(prog_ptr, hi, 1ULL, 1ULL) == 0ULL) { return 0ULL; }
  return sc_bvp_check_const01(prog_ptr, lo, w - 1ULL, 0ULL);
}

u64 sc_bvp_check_limbs_const(u64 prob_ptr, u64 lit_a0, u64 lit_a1,
                             u64 prog_ptr, u64 nid, u64 w) {
  if (w == 0ULL) { return 0ULL; }
  u64 cw_off = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_CONST, w, 0ULL);
  if (cw_off == SC_NONE_ID) { return 0ULL; }
  u64 cw_base = 32ULL + sc_rd32(prog_ptr, 8ULL) * 8ULL;
  u64 lit_sec = sc_prob_section_off(prob_ptr, 4ULL);
  u64 nw = (w + 31ULL) >> 5ULL;
  u64 rem = w & 31ULL;
  u64 j = 0ULL;
  while (j < nw) {
    u64 lidx = j >> 1ULL;
    u64 exp = 0ULL;
    if (lidx < lit_a1) {
      u64 limb = sc_rd64(prob_ptr, lit_sec + (lit_a0 + lidx) * 8ULL);
      exp = ((j & 1ULL) == 0ULL) ? (limb & 0xFFFFFFFFULL) : (limb >> 32ULL);
    }
    u64 got = sc_rd32(prog_ptr, cw_base + (cw_off + j) * 4ULL);
    if (j + 1ULL == nw && rem != 0ULL) {
      u64 m = (1ULL << rem) - 1ULL;
      exp = exp & m;
      got = got & m;
    }
    if (got != exp) { return 0ULL; }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_bvp_check_neg(u64 prog_ptr, u64 nid, u64 w, u64 x) {
  u64 nx = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_ADD, w, 0ULL);
  u64 one = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_ADD, w, 1ULL);
  if (nx == SC_NONE_ID || one == SC_NONE_ID) { return 0ULL; }
  if (sc_bvp_match_un(prog_ptr, nx, (u64)BV_OP_NOT, w, x) == 0ULL) { return 0ULL; }
  return sc_bvp_check_const01(prog_ptr, one, w, 1ULL);
}

u64 sc_bvp_check_ext(u64 prog_ptr, u64 nid, u64 xw, u64 x, u64 k_and_sgn) {
  u64 k = k_and_sgn >> 1ULL;
  u64 sgn = k_and_sgn & 1ULL;
  if (k == 0ULL) { return (nid == x) ? 1ULL : 0ULL; }
  if (xw == 0ULL) { return 0ULL; }
  u64 hi = sc_bvp_match_r(prog_ptr, nid, (u64)BV_OP_APPEND, xw + k, x);
  if (hi == SC_NONE_ID) { return 0ULL; }
  if (sgn == 0ULL) { return sc_bvp_check_const01(prog_ptr, hi, k, 0ULL); }
  u64 sb = hi;
  if (k > 1ULL) {
    sb = sc_bvp_match_r(prog_ptr, hi, (u64)BV_OP_REPLICATE, k, k);
    if (sb == SC_NONE_ID) { return 0ULL; }
  }
  if (xw == 1ULL) { return (sb == x) ? 1ULL : 0ULL; }
  return sc_bvp_match_bin(prog_ptr, sb, (u64)BV_OP_EXTRACT, 1ULL, xw - 1ULL, x);
}

u64 sc_bvp_check_is_zero(u64 prog_ptr, u64 nid, u64 w, u64 x) {
  if (w == 0ULL) { return 0ULL; }
  u64 nz = sc_bvp_get_arg(prog_ptr, nid, (u64)BV_OP_NOT, 1ULL, 0ULL);
  if (nz == SC_NONE_ID) { return 0ULL; }
  u64 od = nz;
  if (w > 1ULL) {
    od = sc_bvp_match_l(prog_ptr, nz, (u64)BV_OP_EXTRACT, 1ULL, w - 1ULL);
    if (od == SC_NONE_ID) { return 0ULL; }
  }
  u64 nx = sc_bvp_match_l(prog_ptr, od, (u64)BV_OP_OR, w, x);
  if (nx == SC_NONE_ID) { return 0ULL; }
  return sc_bvp_check_neg(prog_ptr, nx, w, x);
}

u64 sc_bvp_check_fold(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr,
                      u64 tid, u64 bvp_nid, u64 want_op) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 po = sc_rd32(prob_ptr, rec);
  u64 len = sc_rd32(prob_ptr, rec + 4ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  if (len == 0ULL) {
    if (want_op == (u64)BV_OP_GATE_AND) {
      return sc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BCONST, 1ULL, 1ULL);
    }
    if (want_op == (u64)BV_OP_GATE_OR || want_op == (u64)BV_OP_GATE_XOR) {
      return sc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BCONST, 1ULL, 0ULL);
    }
    return 0ULL;
  }
  u64 cur_w = (rkind == SC_SORT_BV) ? sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL) : 1ULL;
  u64 cur = bvp_nid;
  u64 k = len;
  while (k > 1ULL) {
    k = k - 1ULL;
    u64 ck = sc_rd32(prob_ptr, pool_off + (po + k) * 4ULL);
    u64 bk = sc_rd32(tmap_ptr, ck * 4ULL);
    if (bk == SC_NONE_ID) { return 0ULL; }
    cur = sc_bvp_match_r(prog_ptr, cur, want_op, cur_w, bk);
    if (cur == SC_NONE_ID) { return 0ULL; }
    if (want_op == (u64)BV_OP_APPEND) {
      u64 csid = sc_rd32(prob_ptr, node_off + ck * 16ULL + 12ULL);
      u64 cw = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 8ULL);
      if (cw >= cur_w) { return 0ULL; }
      cur_w = cur_w - cw;
    }
  }
  u64 b0 = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + po * 4ULL) * 4ULL);
  if (b0 == SC_NONE_ID) { return 0ULL; }
  return (cur == b0) ? 1ULL : 0ULL;
}

u64 sc_bvp_check_int_proj(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr,
                          u64 int_tid, u64 bvp_nid, u64 w_and_safe) {
  u64 w = w_and_safe >> 1ULL;
  u64 need_safe = w_and_safe & 1ULL;
  if (w == 0ULL) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 rec = node_off + int_tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (ar == SC_AR_LITERAL && (op == SC_OP_INT_POS || op == SC_OP_INT_NEG)) {
    if (need_safe == 1ULL && (a1 >= 0x400000ULL || a1 * 64ULL + 1ULL > w)) { return 0ULL; }
    if (op == SC_OP_INT_POS) {
      return sc_bvp_check_limbs_const(prob_ptr, a0, a1, prog_ptr, bvp_nid, w);
    }
    u64 nx = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, 0ULL);
    u64 cnode = sc_bvp_get_arg(prog_ptr, nx, (u64)BV_OP_NOT, w, 0ULL);
    if (cnode == SC_NONE_ID || sc_bvp_check_neg(prog_ptr, bvp_nid, w, cnode) == 0ULL) {
      return 0ULL;
    }
    return sc_bvp_check_limbs_const(prob_ptr, a0, a1, prog_ptr, cnode, w);
  }
  if (ar == SC_AR_INLINE1 && op == SC_OP_BV_SIZE) {
    u64 xsid = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
    u64 xw = sc_rd32(prob_ptr, sort_off + xsid * 16ULL + 8ULL);
    if (need_safe == 1ULL && w < 33ULL) { return 0ULL; }
    u64 cw_off = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_CONST, w, 0ULL);
    if (cw_off == SC_NONE_ID) { return 0ULL; }
    u64 cw_base = 32ULL + sc_rd32(prog_ptr, 8ULL) * 8ULL;
    u64 nw = (w + 31ULL) >> 5ULL;
    u64 rem = w & 31ULL;
    u64 j = 0ULL;
    while (j < nw) {
      u64 got = sc_rd32(prog_ptr, cw_base + (cw_off + j) * 4ULL);
      u64 exp = (j == 0ULL) ? xw : 0ULL;
      if (j + 1ULL == nw && rem != 0ULL) {
        u64 m = (1ULL << rem) - 1ULL;
        got = got & m;
        exp = exp & m;
      }
      if (got != exp) { return 0ULL; }
      j = j + 1ULL;
    }
    return 1ULL;
  }
  if (ar == SC_AR_INLINE1 && (op == SC_OP_UBV_TO_INT || op == SC_OP_SBV_TO_INT)) {
    u64 bx = sc_rd32(tmap_ptr, a0 * 4ULL);
    if (bx == SC_NONE_ID) { return 0ULL; }
    u64 xsid = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
    u64 xw = sc_rd32(prob_ptr, sort_off + xsid * 16ULL + 8ULL);
    u64 is_sgn = (op == SC_OP_SBV_TO_INT) ? 1ULL : 0ULL;
    if (need_safe == 1ULL && ((is_sgn == 0ULL && w < xw + 1ULL) || (is_sgn == 1ULL && w < xw))) {
      return 0ULL;
    }
    if (w == xw) { return (bvp_nid == bx) ? 1ULL : 0ULL; }
    if (w < xw) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EXTRACT, w, 0ULL, bx); }
    return sc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, ((w - xw) << 1ULL) | is_sgn);
  }
  return 0ULL;
}

u64 sc_bvp_check_bv_simple(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr,
                           u64 vmap_ptr, u64 tid, u64 bvp_nid) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  u64 w = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
  u64 slot = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_VAR, w, 0ULL);
  if (slot < sc_rd32(prog_ptr, 8ULL) && sc_rd32(vmap_ptr, slot * 4ULL) == tid) { return 1ULL; }
  if (ar == SC_AR_LITERAL && op == SC_OP_BV_LIT) {
    return sc_bvp_check_limbs_const(prob_ptr, a0, a1, prog_ptr, bvp_nid, w);
  }
  if (ar == SC_AR_INLINE1) {
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    if (b0 == SC_NONE_ID) { return 0ULL; }
    if (op == SC_OP_PURIFY) { return (bvp_nid == b0) ? 1ULL : 0ULL; }
    if (op == SC_OP_BV_NOT) { return sc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, b0); }
    if (op == SC_OP_BV_NEG) { return sc_bvp_check_neg(prog_ptr, bvp_nid, w, b0); }
    return 0ULL;
  }
  if (ar != SC_AR_INLINE2) { return 0ULL; }
  u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
  u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
  if (b0 == SC_NONE_ID || b1 == SC_NONE_ID) { return 0ULL; }
  if (op == SC_OP_BV_AND) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_AND, w, b0, b1); }
  if (op == SC_OP_BV_OR)  { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, b0, b1); }
  if (op == SC_OP_BV_XOR) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_XOR, w, b0, b1); }
  if (op == SC_OP_BV_ADD) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, b0, b1); }
  if (op == SC_OP_BV_MUL) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_MUL, w, b0, b1); }
  if (op == SC_OP_BV_UREM) {
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_UMOD, w, b0, b1);
  }
  if (op == SC_OP_BV_SHL) { return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_SHL, w, b0, b1); }
  if (op == SC_OP_BV_LSHR) {
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_USHR, w, b0, b1);
  }
  if (op == SC_OP_BV_ASHR) {
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ASHR, w, b0, b1);
  }
  if (op == SC_OP_BV_CONCAT) {
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_APPEND, w, b0, b1);
  }
  if (op == SC_OP_BV_NAND || op == SC_OP_BV_NOR || op == SC_OP_BV_XNOR) {
    u64 inner = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, w, 0ULL);
    u64 bop = (op == SC_OP_BV_NAND) ? (u64)BV_OP_AND
              : ((op == SC_OP_BV_NOR) ? (u64)BV_OP_OR : (u64)BV_OP_XOR);
    return sc_bvp_match_bin(prog_ptr, inner, bop, w, b0, b1);
  }
  if (op == SC_OP_BV_SUB) {
    u64 ny = sc_bvp_match_l(prog_ptr, bvp_nid, (u64)BV_OP_ADD, w, b0);
    return sc_bvp_check_neg(prog_ptr, ny, w, b1);
  }
  return 0ULL;
}

u64 sc_bvp_check_bv_ext(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr, u64 tid, u64 bvp_nid) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  u64 w = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
  if (ar == SC_AR_INLINE2 && op == SC_OP_BV_UDIV) {
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
    if (b0 == SC_NONE_ID || b1 == SC_NONE_ID) { return 0ULL; }
    u64 q = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, 0ULL);
    u64 msk = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_OR, w, 1ULL);
    if (sc_bvp_match_bin(prog_ptr, q, (u64)BV_OP_UDIV, w, b0, b1) == 0ULL) { return 0ULL; }
    u64 yz = (w == 1ULL) ? msk : sc_bvp_match_r(prog_ptr, msk, (u64)BV_OP_REPLICATE, w, w);
    return sc_bvp_check_is_zero(prog_ptr, yz, w, b1);
  }
  if (ar == SC_AR_INLINE2 && op == SC_OP_BV_COMP) {
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
    if (b0 == SC_NONE_ID || b1 == SC_NONE_ID || w != 1ULL) { return 0ULL; }
    u64 csid = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
    u64 cw = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 8ULL);
    u64 nz = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_NOT, 1ULL, 0ULL);
    u64 od = (cw == 1ULL) ? nz : sc_bvp_match_l(prog_ptr, nz, (u64)BV_OP_EXTRACT, 1ULL, cw - 1ULL);
    u64 d = sc_bvp_get_arg(prog_ptr, od, (u64)BV_OP_OR, cw, 0ULL);
    if (sc_bvp_match_bin(prog_ptr, d, (u64)BV_OP_XOR, cw, b0, b1) == 0ULL) { return 0ULL; }
    return sc_bvp_check_is_zero(prog_ptr, bvp_nid, cw, d);
  }
  if (ar == SC_AR_INLINE2 &&
      ((op >= SC_OP_BV_ZEXT && op <= SC_OP_BV_ROTR) || op == SC_OP_INT_TO_BV)) {
    u64 kenc = sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit, a0);
    if ((kenc & 1ULL) == 0ULL) { return 0ULL; }
    u64 k = kenc >> 1ULL;
    if (op == SC_OP_INT_TO_BV) {
      return (k == w) ? sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, a1, bvp_nid, w << 1ULL)
                      : 0ULL;
    }
    u64 bx = sc_rd32(tmap_ptr, a1 * 4ULL);
    if (bx == SC_NONE_ID) { return 0ULL; }
    u64 xsid = sc_rd32(prob_ptr, node_off + a1 * 16ULL + 12ULL);
    u64 xw = sc_rd32(prob_ptr, sort_off + xsid * 16ULL + 8ULL);
    if (op == SC_OP_BV_ZEXT) { return sc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, k << 1ULL); }
    if (op == SC_OP_BV_SEXT) {
      return sc_bvp_check_ext(prog_ptr, bvp_nid, xw, bx, (k << 1ULL) | 1ULL);
    }
    if (op == SC_OP_BV_REPEAT) {
      if (k == 1ULL) { return (bvp_nid == bx) ? 1ULL : 0ULL; }
      return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_REPLICATE, w, bx, k);
    }
    u64 rem = k % w;
    if (rem == 0ULL && bvp_nid == bx) { return 1ULL; }
    u64 rop = (op == SC_OP_BV_ROTL) ? (u64)BV_OP_ROTL : (u64)BV_OP_ROTR;
    if (sc_bvp_match_bin(prog_ptr, bvp_nid, rop, w, bx, rem) == 1ULL) { return 1ULL; }
    return sc_bvp_match_bin(prog_ptr, bvp_nid, rop, w, bx, k);
  }
  if (ar == SC_AR_POOLED && op == SC_OP_BV_EXTRACT && a1 == 3ULL) {
    u64 lo_enc = sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit,
                                 sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL));
    u64 bx = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL) * 4ULL);
    if ((lo_enc & 1ULL) == 0ULL || bx == SC_NONE_ID) { return 0ULL; }
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_EXTRACT, w, lo_enc >> 1ULL, bx);
  }
  if (ar == SC_AR_POOLED) {
    u64 want = SC_NONE_ID;
    if (op == SC_OP_BV_AND) { want = (u64)BV_OP_AND; }
    else if (op == SC_OP_BV_OR) { want = (u64)BV_OP_OR; }
    else if (op == SC_OP_BV_XOR) { want = (u64)BV_OP_XOR; }
    else if (op == SC_OP_BV_ADD) { want = (u64)BV_OP_ADD; }
    else if (op == SC_OP_BV_MUL) { want = (u64)BV_OP_MUL; }
    else if (op == SC_OP_BV_CONCAT) { want = (u64)BV_OP_APPEND; }
    if (want != SC_NONE_ID) {
      return sc_bvp_check_fold(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, want);
    }
  }
  return 0ULL;
}

u64 sc_bvp_check_int_cmp(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr, u64 tid, u64 bvp_nid) {
  u64 rec = sc_prob_section_off(prob_ptr, 2ULL) + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  if ((w2 >> 16ULL) != SC_AR_INLINE2) { return 0ULL; }
  if (op == SC_OP_EQ) {
    u64 lhs = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 rhs = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, 1ULL);
    if (lhs >= sc_rd32(prog_ptr, 12ULL) || rhs == SC_NONE_ID) { return 0ULL; }
    u64 w = sc_rd32(prog_ptr, sc_bvp_node_off(prog_ptr, lhs) + 4ULL);
    if (sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, a0, lhs, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    return sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, a1, rhs, (w << 1ULL) | 1ULL);
  }
  if (op < SC_OP_INT_LE || op > SC_OP_INT_GT) { return 0ULL; }
  u64 inv = (op == SC_OP_INT_LE || op == SC_OP_INT_GE) ? 1ULL : 0ULL;
  u64 swp = (op == SC_OP_INT_LE || op == SC_OP_INT_GT) ? 1ULL : 0ULL;
  u64 cmp = (inv == 1ULL) ? sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL)
                          : bvp_nid;
  u64 fx = sc_bvp_get_arg(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, 0ULL);
  u64 fy = sc_bvp_get_arg(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, 1ULL);
  if (fx >= sc_rd32(prog_ptr, 12ULL) || fy >= sc_rd32(prog_ptr, 12ULL)) { return 0ULL; }
  u64 w = sc_rd32(prog_ptr, sc_bvp_node_off(prog_ptr, fx) + 4ULL);
  u64 b0 = sc_bvp_get_arg(prog_ptr, fx, (u64)BV_OP_XOR, w, 0ULL);
  u64 im0 = sc_bvp_get_arg(prog_ptr, fx, (u64)BV_OP_XOR, w, 1ULL);
  u64 b1 = sc_bvp_get_arg(prog_ptr, fy, (u64)BV_OP_XOR, w, 0ULL);
  u64 im1 = sc_bvp_get_arg(prog_ptr, fy, (u64)BV_OP_XOR, w, 1ULL);
  if (sc_bvp_check_const_special(prog_ptr, im0, w, 1ULL) == 0ULL ||
      sc_bvp_check_const_special(prog_ptr, im1, w, 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 t0 = (swp == 1ULL) ? a1 : a0;
  u64 t1 = (swp == 1ULL) ? a0 : a1;
  if (sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, t0, b0, (w << 1ULL) | 1ULL) == 0ULL) {
    return 0ULL;
  }
  return sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, t1, b1, (w << 1ULL) | 1ULL);
}

u64 sc_bvp_check_bool_core(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr,
                           u64 vmap_ptr, u64 tid, u64 bvp_nid) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  u64 vn = sc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_GETLSBD, 1ULL, 0ULL);
  u64 slot = sc_bvp_get_arg(prog_ptr, vn, (u64)BV_OP_VAR, 1ULL, 0ULL);
  if (slot < sc_rd32(prog_ptr, 8ULL) && sc_rd32(vmap_ptr, slot * 4ULL) == tid) { return 1ULL; }
  if (ar == SC_AR_INLINE0 && (op == SC_OP_BOOL_TRUE || op == SC_OP_BOOL_FALSE)) {
    u64 bit = (op == SC_OP_BOOL_TRUE) ? 1ULL : 0ULL;
    return sc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BCONST, 1ULL, bit);
  }
  if (ar == SC_AR_INLINE1) {
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    if (b0 == SC_NONE_ID) { return 0ULL; }
    if (op == SC_OP_PURIFY) { return (bvp_nid == b0) ? 1ULL : 0ULL; }
    if (op == SC_OP_NOT) { return sc_bvp_match_un(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, b0); }
    return 0ULL;
  }
  if (ar == SC_AR_POOLED) {
    if (op == SC_OP_ITE && a1 == 3ULL) {
      u64 b0 = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + a0 * 4ULL) * 4ULL);
      u64 b1 = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL) * 4ULL);
      u64 b2 = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL) * 4ULL);
      if (b0 == SC_NONE_ID || b1 == SC_NONE_ID || b2 == SC_NONE_ID) { return 0ULL; }
      if (sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ITE, 1ULL, b0, b1) == 0ULL) {
        return 0ULL;
      }
      return (sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_ITE, 1ULL, 2ULL) == b2) ? 1ULL : 0ULL;
    }
    u64 want = (op == SC_OP_AND) ? (u64)BV_OP_GATE_AND
               : ((op == SC_OP_OR) ? (u64)BV_OP_GATE_OR
                  : ((op == SC_OP_XOR) ? (u64)BV_OP_GATE_XOR : SC_NONE_ID));
    if (want != SC_NONE_ID) {
      return sc_bvp_check_fold(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, want);
    }
    return 0ULL;
  }
  if (ar != SC_AR_INLINE2) { return 0ULL; }
  if (op == SC_OP_AND || op == SC_OP_OR || op == SC_OP_XOR || op == SC_OP_IMPLIES) {
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
    if (b0 == SC_NONE_ID || b1 == SC_NONE_ID) { return 0ULL; }
    if (op == SC_OP_IMPLIES) {
      u64 nb0 = sc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_GATE_OR, 1ULL, b1);
      return sc_bvp_match_un(prog_ptr, nb0, (u64)BV_OP_BNOT, 1ULL, b0);
    }
    u64 gop = (op == SC_OP_AND) ? (u64)BV_OP_GATE_AND
              : ((op == SC_OP_OR) ? (u64)BV_OP_GATE_OR : (u64)BV_OP_GATE_XOR);
    return sc_bvp_match_bin(prog_ptr, bvp_nid, gop, 1ULL, b0, b1);
  }
  if (op == SC_OP_EQ || op == SC_OP_DISTINCT) {
    u64 csid = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
    u64 ckind = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 4ULL);
    if (ckind == SC_SORT_INT && op == SC_OP_EQ) {
      return sc_bvp_check_int_cmp(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid);
    }
    u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
    u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
    if (b0 == SC_NONE_ID || b1 == SC_NONE_ID) { return 0ULL; }
    if (ckind == SC_SORT_BOOL) {
      u64 gop = (op == SC_OP_EQ) ? (u64)BV_OP_GATE_BEQ : (u64)BV_OP_GATE_XOR;
      return sc_bvp_match_bin(prog_ptr, bvp_nid, gop, 1ULL, b0, b1);
    }
    if (ckind == SC_SORT_BV) {
      u64 eq = (op == SC_OP_EQ) ? bvp_nid
                                : sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
      return sc_bvp_match_bin(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, b0, b1);
    }
  }
  if (op >= SC_OP_INT_LE && op <= SC_OP_INT_GT) {
    return sc_bvp_check_int_cmp(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid);
  }
  return 0ULL;
}

u64 sc_bvp_check_bv_pred(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr, u64 tid, u64 bvp_nid) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (ar != SC_AR_INLINE1 && ar != SC_AR_INLINE2) { return 0ULL; }
  u64 csid = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
  u64 w = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 8ULL);
  u64 b0 = sc_rd32(tmap_ptr, a0 * 4ULL);
  if (b0 == SC_NONE_ID) { return 0ULL; }
  if (ar == SC_AR_INLINE1 && op == SC_OP_BV_NEGO) {
    u64 im = sc_bvp_match_l(prog_ptr, bvp_nid, (u64)BV_OP_EQ, 1ULL, b0);
    return sc_bvp_check_const_special(prog_ptr, im, w, 1ULL);
  }
  if (ar != SC_AR_INLINE2) { return 0ULL; }
  u64 b1 = sc_rd32(tmap_ptr, a1 * 4ULL);
  if (b1 == SC_NONE_ID) { return 0ULL; }
  if (op >= SC_OP_BV_ULT && op <= SC_OP_BV_SGE) {
    u64 is_s = (op >= SC_OP_BV_SLT) ? 1ULL : 0ULL;
    u64 swp = (op == SC_OP_BV_UGT || op == SC_OP_BV_ULE ||
               op == SC_OP_BV_SGT || op == SC_OP_BV_SLE) ? 1ULL : 0ULL;
    u64 inv = (op == SC_OP_BV_ULE || op == SC_OP_BV_UGE ||
               op == SC_OP_BV_SLE || op == SC_OP_BV_SGE) ? 1ULL : 0ULL;
    u64 cmp = (inv == 1ULL) ? sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL)
                            : bvp_nid;
    u64 lhs = (swp == 1ULL) ? b1 : b0;
    u64 rhs = (swp == 1ULL) ? b0 : b1;
    if (is_s == 0ULL) { return sc_bvp_match_bin(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, lhs, rhs); }
    u64 fx = sc_bvp_get_arg(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, 0ULL);
    u64 fy = sc_bvp_get_arg(prog_ptr, cmp, (u64)BV_OP_ULT, 1ULL, 1ULL);
    u64 im0 = sc_bvp_match_l(prog_ptr, fx, (u64)BV_OP_XOR, w, lhs);
    u64 im1 = sc_bvp_match_l(prog_ptr, fy, (u64)BV_OP_XOR, w, rhs);
    if (sc_bvp_check_const_special(prog_ptr, im0, w, 1ULL) == 0ULL) { return 0ULL; }
    return sc_bvp_check_const_special(prog_ptr, im1, w, 1ULL);
  }
  if (op == SC_OP_BV_USUBO) {
    return sc_bvp_match_bin(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b0, b1);
  }
  if (op == SC_OP_BV_UADDO) {
    u64 s = sc_bvp_match_r(prog_ptr, bvp_nid, (u64)BV_OP_ULT, 1ULL, b0);
    return sc_bvp_match_bin(prog_ptr, s, (u64)BV_OP_ADD, w, b0, b1);
  }
  if (op == SC_OP_BV_SADDO || op == SC_OP_BV_SSUBO) {
    u64 g0 = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    u64 g1 = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    u64 w0 = (op == SC_OP_BV_SADDO) ? (u64)BV_OP_GATE_BEQ : (u64)BV_OP_GATE_XOR;
    u64 sx = sc_bvp_get_arg(prog_ptr, g0, w0, 1ULL, 0ULL);
    u64 sy = sc_bvp_get_arg(prog_ptr, g0, w0, 1ULL, 1ULL);
    u64 sx2 = sc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 0ULL);
    u64 sr = sc_bvp_get_arg(prog_ptr, g1, (u64)BV_OP_GATE_XOR, 1ULL, 1ULL);
    if (sc_bvp_match_bin(prog_ptr, sx, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL ||
        sc_bvp_match_bin(prog_ptr, sy, (u64)BV_OP_GETLSBD, 1ULL, b1, w - 1ULL) == 0ULL ||
        sc_bvp_match_bin(prog_ptr, sx2, (u64)BV_OP_GETLSBD, 1ULL, b0, w - 1ULL) == 0ULL) {
      return 0ULL;
    }
    u64 res = sc_bvp_match_r(prog_ptr, sr, (u64)BV_OP_GETLSBD, 1ULL, w - 1ULL);
    if (op == SC_OP_BV_SADDO) {
      return sc_bvp_match_bin(prog_ptr, res, (u64)BV_OP_ADD, w, b0, b1);
    }
    return sc_bvp_check_neg(prog_ptr, sc_bvp_match_l(prog_ptr, res, (u64)BV_OP_ADD, w, b0), w, b1);
  }
  if (op == SC_OP_BV_UMULO || op == SC_OP_BV_SMULO) {
    u64 eq = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_BNOT, 1ULL, 0ULL);
    u64 hi = sc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 rhs = sc_bvp_get_arg(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, 1ULL);
    u64 prod = sc_bvp_match_l(prog_ptr, hi, (u64)BV_OP_EXTRACT, w, w);
    u64 ex = sc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 0ULL);
    u64 ey = sc_bvp_get_arg(prog_ptr, prod, (u64)BV_OP_MUL, w + w, 1ULL);
    if (ex == SC_NONE_ID || ey == SC_NONE_ID) { return 0ULL; }
    u64 sgn = (op == SC_OP_BV_SMULO) ? 1ULL : 0ULL;
    if (sc_bvp_check_ext(prog_ptr, ex, w, b0, (w << 1ULL) | sgn) == 0ULL ||
        sc_bvp_check_ext(prog_ptr, ey, w, b1, (w << 1ULL) | sgn) == 0ULL) {
      return 0ULL;
    }
    if (sgn == 0ULL) { return sc_bvp_check_const01(prog_ptr, rhs, w, 0ULL); }
    u64 lmsb = (w == 1ULL) ? rhs : sc_bvp_match_r(prog_ptr, rhs, (u64)BV_OP_REPLICATE, w, w);
    return sc_bvp_match_bin(prog_ptr, lmsb, (u64)BV_OP_EXTRACT, 1ULL, w - 1ULL, prod);
  }
  if (op == SC_OP_BV_SDIVO) {
    u64 e1 = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    u64 e2 = sc_bvp_get_arg(prog_ptr, bvp_nid, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
    u64 im = sc_bvp_match_l(prog_ptr, e1, (u64)BV_OP_EQ, 1ULL, b0);
    u64 ao = sc_bvp_match_l(prog_ptr, e2, (u64)BV_OP_EQ, 1ULL, b1);
    if (sc_bvp_check_const_special(prog_ptr, im, w, 1ULL) == 0ULL) { return 0ULL; }
    return sc_bvp_check_const_special(prog_ptr, ao, w, 0ULL);
  }
  return 0ULL;
}

u64 sc_bvp_check_sdiv_branch(u64 prog_ptr, u64 br, u64 a, u64 b, u64 z, u64 w_and_neg) {
  u64 w = w_and_neg >> 1ULL;
  u64 neg = w_and_neg & 1ULL;
  u64 cond = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z0 = sc_bvp_match_l(prog_ptr, cond, (u64)BV_OP_EQ, 1ULL, b);
  u64 zval = sc_bvp_match_l(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, z);
  u64 qval = sc_bvp_match_l(prog_ptr, bf, (u64)BV_OP_EQ, 1ULL, z);
  if (sc_bvp_check_const01(prog_ptr, z0, w, 0ULL) == 0ULL) { return 0ULL; }
  if (neg == 0ULL) {
    if (sc_bvp_check_const_special(prog_ptr, zval, w, 0ULL) == 0ULL) { return 0ULL; }
    return sc_bvp_match_bin(prog_ptr, qval, (u64)BV_OP_UDIV, w, a, b);
  }
  if (sc_bvp_check_const01(prog_ptr, zval, w, 1ULL) == 0ULL) { return 0ULL; }
  u64 nq = sc_bvp_get_arg(prog_ptr, qval, (u64)BV_OP_ADD, w, 0ULL);
  u64 qraw = sc_bvp_get_arg(prog_ptr, nq, (u64)BV_OP_NOT, w, 0ULL);
  if (sc_bvp_check_neg(prog_ptr, qval, w, qraw) == 0ULL) { return 0ULL; }
  return sc_bvp_match_bin(prog_ptr, qraw, (u64)BV_OP_UDIV, w, a, b);
}

u64 sc_bvp_check_smod_branch(u64 prog_ptr, u64 br, u64 u, u64 y, u64 z, u64 w_and_sub) {
  u64 w = w_and_sub >> 1ULL;
  u64 is_sub = w_and_sub & 1ULL;
  u64 cond = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = sc_bvp_get_arg(prog_ptr, br, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z0 = sc_bvp_match_l(prog_ptr, cond, (u64)BV_OP_EQ, 1ULL, u);
  if (sc_bvp_check_const01(prog_ptr, z0, w, 0ULL) == 0ULL) { return 0ULL; }
  if (sc_bvp_match_bin(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, z, u) == 0ULL) { return 0ULL; }
  u64 rhs = sc_bvp_match_l(prog_ptr, bf, (u64)BV_OP_EQ, 1ULL, z);
  if (is_sub == 0ULL) { return sc_bvp_match_bin(prog_ptr, rhs, (u64)BV_OP_ADD, w, u, y); }
  return sc_bvp_check_neg(prog_ptr, sc_bvp_match_l(prog_ptr, rhs, (u64)BV_OP_ADD, w, y), w, u);
}

u64 sc_bvp_check_signed_div_conj(u64 prog_ptr, u64 cj, u64 x, u64 y, u64 z, u64 w_and_kind) {
  u64 w = w_and_kind >> 2ULL;
  u64 kind = w_and_kind & 3ULL;
  if (w == 0ULL) { return 0ULL; }
  u64 sx = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 bt = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL);
  if (sc_bvp_match_bin(prog_ptr, sx, (u64)BV_OP_GETLSBD, 1ULL, x, w - 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 sy1 = sc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 b_tt = sc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 b_tf = sc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 sy2 = sc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 0ULL);
  u64 b_ft = sc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 b_ff = sc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 2ULL);
  if (sc_bvp_match_bin(prog_ptr, sy1, (u64)BV_OP_GETLSBD, 1ULL, y, w - 1ULL) == 0ULL ||
      sc_bvp_match_bin(prog_ptr, sy2, (u64)BV_OP_GETLSBD, 1ULL, y, w - 1ULL) == 0ULL) {
    return 0ULL;
  }
  if (kind == 0ULL) {
    u64 ttc = sc_bvp_get_arg(prog_ptr, b_tt, (u64)BV_OP_ITE, 1ULL, 0ULL);
    u64 ttf = sc_bvp_get_arg(prog_ptr, b_tt, (u64)BV_OP_ITE, 1ULL, 2ULL);
    u64 ny = sc_bvp_get_arg(prog_ptr, ttc, (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 u_tt = sc_bvp_match_l(prog_ptr, ttf, (u64)BV_OP_EQ, 1ULL, z);
    u64 nx = sc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UDIV, w, 0ULL);
    if (sc_bvp_check_neg(prog_ptr, nx, w, x) == 0ULL ||
        sc_bvp_check_neg(prog_ptr, ny, w, y) == 0ULL) {
      return 0ULL;
    }
    if (sc_bvp_check_sdiv_branch(prog_ptr, b_ff, x, y, z, w << 1ULL) == 0ULL) { return 0ULL; }
    if (sc_bvp_check_sdiv_branch(prog_ptr, b_ft, x, ny, z, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    if (sc_bvp_check_sdiv_branch(prog_ptr, b_tf, nx, y, z, (w << 1ULL) | 1ULL) == 0ULL) {
      return 0ULL;
    }
    return sc_bvp_check_sdiv_branch(prog_ptr, b_tt, nx, ny, z, w << 1ULL);
  }
  u64 n_utt = sc_bvp_match_l(prog_ptr, b_tt, (u64)BV_OP_EQ, 1ULL, z);
  u64 u_tt = sc_bvp_get_arg(prog_ptr, sc_bvp_get_arg(prog_ptr, n_utt, (u64)BV_OP_ADD, w, 0ULL),
                            (u64)BV_OP_NOT, w, 0ULL);
  u64 nx = sc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UMOD, w, 0ULL);
  u64 ny = sc_bvp_get_arg(prog_ptr, u_tt, (u64)BV_OP_UMOD, w, 1ULL);
  if (sc_bvp_check_neg(prog_ptr, nx, w, x) == 0ULL ||
      sc_bvp_check_neg(prog_ptr, ny, w, y) == 0ULL ||
      sc_bvp_check_neg(prog_ptr, n_utt, w, u_tt) == 0ULL) {
    return 0ULL;
  }
  u64 u_ff = sc_bvp_match_l(prog_ptr, b_ff, (u64)BV_OP_EQ, 1ULL, z);
  if (sc_bvp_match_bin(prog_ptr, u_ff, (u64)BV_OP_UMOD, w, x, y) == 0ULL) { return 0ULL; }
  if (kind == 1ULL) {
    u64 u_ft = sc_bvp_match_l(prog_ptr, b_ft, (u64)BV_OP_EQ, 1ULL, z);
    u64 n_utf = sc_bvp_match_l(prog_ptr, b_tf, (u64)BV_OP_EQ, 1ULL, z);
    u64 u_tf = sc_bvp_get_arg(prog_ptr, sc_bvp_get_arg(prog_ptr, n_utf, (u64)BV_OP_ADD, w, 0ULL),
                              (u64)BV_OP_NOT, w, 0ULL);
    if (sc_bvp_match_bin(prog_ptr, u_ft, (u64)BV_OP_UMOD, w, x, ny) == 0ULL ||
        sc_bvp_check_neg(prog_ptr, n_utf, w, u_tf) == 0ULL) {
      return 0ULL;
    }
    return sc_bvp_match_bin(prog_ptr, u_tf, (u64)BV_OP_UMOD, w, nx, y);
  }
  if (kind == 2ULL) {
    u64 u_ft = sc_bvp_get_arg(prog_ptr, sc_bvp_get_arg(prog_ptr, b_ft, (u64)BV_OP_ITE, 1ULL, 0ULL),
                              (u64)BV_OP_EQ, 1ULL, 0ULL);
    u64 u_tf = sc_bvp_get_arg(prog_ptr, sc_bvp_get_arg(prog_ptr, b_tf, (u64)BV_OP_ITE, 1ULL, 0ULL),
                              (u64)BV_OP_EQ, 1ULL, 0ULL);
    if (sc_bvp_match_bin(prog_ptr, u_ft, (u64)BV_OP_UMOD, w, x, ny) == 0ULL ||
        sc_bvp_match_bin(prog_ptr, u_tf, (u64)BV_OP_UMOD, w, nx, y) == 0ULL) {
      return 0ULL;
    }
    if (sc_bvp_check_smod_branch(prog_ptr, b_ft, u_ft, y, z, w << 1ULL) == 0ULL) { return 0ULL; }
    return sc_bvp_check_smod_branch(prog_ptr, b_tf, u_tf, y, z, (w << 1ULL) | 1ULL);
  }
  return 0ULL;
}

u64 sc_bvp_extract_def_z(u64 prog_ptr, u64 cj) {
  u64 gl = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 0ULL);
  if (gl != SC_NONE_ID) {
    return sc_bvp_match_r(prog_ptr, gl, (u64)BV_OP_GETLSBD, 1ULL, 0ULL);
  }
  u64 bt = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL);
  u64 bf = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL);
  u64 z = sc_bvp_get_arg(prog_ptr, bt, (u64)BV_OP_EQ, 1ULL, 0ULL);
  if (z != SC_NONE_ID) { return z; }
  u64 ff = sc_bvp_get_arg(prog_ptr, bf, (u64)BV_OP_ITE, 1ULL, 2ULL);
  z = sc_bvp_get_arg(prog_ptr, ff, (u64)BV_OP_EQ, 1ULL, 0ULL);
  if (z != SC_NONE_ID) { return z; }
  u64 fbt = sc_bvp_get_arg(prog_ptr, ff, (u64)BV_OP_ITE, 1ULL, 1ULL);
  return sc_bvp_get_arg(prog_ptr, fbt, (u64)BV_OP_EQ, 1ULL, 0ULL);
}

u64 sc_bvp_check_def_conj(u64 prob_ptr, u64 prog_ptr, u64 tmap_ptr,
                          u64 vmap_ptr, u64 cj, u64 n_tmap) {
  u64 z = sc_bvp_extract_def_z(prog_ptr, cj);
  if (z >= sc_rd32(prog_ptr, 12ULL)) { return 0ULL; }
  u64 zo = sc_bvp_node_off(prog_ptr, z);
  if (sc_rd32(prog_ptr, zo) != (u64)BV_OP_VAR) { return 0ULL; }
  u64 slot = sc_rd32(prog_ptr, zo + 8ULL);
  if (slot >= sc_rd32(prog_ptr, 8ULL)) { return 0ULL; }
  u64 tid = sc_rd32(vmap_ptr, slot * 4ULL);
  if (tid >= n_tmap || sc_rd32(tmap_ptr, tid * 4ULL) != z) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_BV) { return 0ULL; }
  u64 w = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
  if (ar == SC_AR_POOLED && op == SC_OP_ITE && a1 == 3ULL) {
    u64 bc = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + a0 * 4ULL) * 4ULL);
    u64 bt = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL) * 4ULL);
    u64 be = sc_rd32(tmap_ptr, sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL) * 4ULL);
    if (bc == SC_NONE_ID || bt == SC_NONE_ID || be == SC_NONE_ID) { return 0ULL; }
    if (sc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, bc) == 0ULL) { return 0ULL; }
    if (sc_bvp_match_bin(prog_ptr, sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 1ULL),
                         (u64)BV_OP_EQ, 1ULL, z, bt) == 0ULL) {
      return 0ULL;
    }
    return sc_bvp_match_bin(prog_ptr, sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_ITE, 1ULL, 2ULL),
                            (u64)BV_OP_EQ, 1ULL, z, be);
  }
  if (ar != SC_AR_INLINE2) { return 0ULL; }
  u64 bx = sc_rd32(tmap_ptr, a0 * 4ULL);
  u64 by = sc_rd32(tmap_ptr, a1 * 4ULL);
  if (bx == SC_NONE_ID || by == SC_NONE_ID) { return 0ULL; }
  if (op == SC_OP_BV_UDIV) {
    return sc_bvp_check_sdiv_branch(prog_ptr, cj, bx, by, z, w << 1ULL);
  }
  if (op == SC_OP_BV_COMP && w == 1ULL) {
    u64 gl = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 0ULL);
    u64 eq = sc_bvp_get_arg(prog_ptr, cj, (u64)BV_OP_GATE_BEQ, 1ULL, 1ULL);
    if (sc_bvp_match_bin(prog_ptr, gl, (u64)BV_OP_GETLSBD, 1ULL, z, 0ULL) == 0ULL) { return 0ULL; }
    return sc_bvp_match_bin(prog_ptr, eq, (u64)BV_OP_EQ, 1ULL, bx, by);
  }
  if (op == SC_OP_BV_SDIV) {
    return sc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, w << 2ULL);
  }
  if (op == SC_OP_BV_SREM) {
    return sc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, (w << 2ULL) | 1ULL);
  }
  if (op == SC_OP_BV_SMOD) {
    return sc_bvp_check_signed_div_conj(prog_ptr, cj, bx, by, z, (w << 2ULL) | 2ULL);
  }
  return 0ULL;
}

u64 sc_bvp_justify_conj(u64 state_ptr, u64 soff, u64 prog_ptr, u64 tail_ptr, u64 cj) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 cert_ptr = st->cert_ptr;
  if (cj == SC_NONE_ID) { return 0ULL; }
  if (sc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_BCONST, 1ULL, 1ULL) == 1ULL) { return 1ULL; }
  u64 n_vmap = sc_rd32(tail_ptr, 0ULL);
  u64 n_tmap = sc_rd32(tail_ptr, 4ULL);
  u64 vmap_ptr = tail_ptr + 16ULL;
  u64 tmap_ptr = vmap_ptr + n_vmap * 4ULL;
  u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
  if (concl < n_tmap) {
    u64 bc = sc_rd32(tmap_ptr, concl * 4ULL);
    if (bc != SC_NONE_ID &&
        sc_bvp_match_un(prog_ptr, cj, (u64)BV_OP_BNOT, 1ULL, bc) == 1ULL) {
      return 1ULL;
    }
  }
  u64 n_asserts = sc_rd32(prob_ptr, 28ULL);
  u64 assert_off = sc_prob_section_off(prob_ptr, 5ULL);
  u64 a = 0ULL;
  while (a < n_asserts) {
    u64 atid = sc_rd32(prob_ptr, assert_off + a * 4ULL);
    if (atid < n_tmap && sc_rd32(tmap_ptr, atid * 4ULL) == cj) { return 1ULL; }
    a = a + 1ULL;
  }
  u64 np = sc_rd32(cert_ptr, soff + 8ULL);
  u32 *facts = (u32 *)(st->work_ptr + st->fact_off);
  u64 p = 0ULL;
  while (p < np) {
    u64 pid = sc_rd32(cert_ptr, soff + (4ULL + p) * 4ULL);
    u64 ftid = (u64)facts[pid];
    if (ftid != SC_NONE_ID && ftid < n_tmap && sc_rd32(tmap_ptr, ftid * 4ULL) == cj) {
      return 1ULL;
    }
    p = p + 1ULL;
  }
  return sc_bvp_check_def_conj(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, cj, n_tmap);
}

u64 sc_bv_lower_verify(u64 state_ptr, u64 soff, u64 prog_ptr, u64 tail_ptr) {
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 n_vars = sc_rd32(prog_ptr, 8ULL);
  u64 n_bnodes = sc_rd32(prog_ptr, 12ULL);
  u64 root = sc_rd32(prog_ptr, 20ULL);
  u64 n_vmap = sc_rd32(tail_ptr, 0ULL);
  u64 n_tmap = sc_rd32(tail_ptr, 4ULL);
  if (n_vmap != n_vars || n_tmap > st->n_prob_nodes) { return 0ULL; }
  u64 vmap_ptr = tail_ptr + 16ULL;
  u64 tmap_ptr = vmap_ptr + n_vmap * 4ULL;
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 bv_idx = sc_rd32(prog_ptr, 32ULL + v * 8ULL);
    u64 vw = sc_rd32(prog_ptr, 32ULL + v * 8ULL + 4ULL);
    u64 vtid = sc_rd32(vmap_ptr, v * 4ULL);
    if (bv_idx != v || vtid >= st->n_prob_nodes) { return 0ULL; }
    u64 vsid = sc_rd32(prob_ptr, node_off + vtid * 16ULL + 12ULL);
    u64 vkind = sc_rd32(prob_ptr, sort_off + vsid * 16ULL + 4ULL);
    if (vkind == SC_SORT_BV) {
      if (sc_rd32(prob_ptr, sort_off + vsid * 16ULL + 8ULL) != vw) { return 0ULL; }
    } else if (vkind == SC_SORT_BOOL) {
      if (vw != 1ULL) { return 0ULL; }
    } else {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n_tmap) {
    u64 bn = sc_rd32(tmap_ptr, i * 4ULL);
    if (bn != SC_NONE_ID) {
      if (bn >= n_bnodes) { return 0ULL; }
      u64 sid = sc_rd32(prob_ptr, node_off + i * 16ULL + 12ULL);
      u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
      u64 ok = 0ULL;
      if (rkind == SC_SORT_BV) {
        ok = sc_bvp_check_bv_simple(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, i, bn);
        if (ok == 0ULL) { ok = sc_bvp_check_bv_ext(prob_ptr, prog_ptr, tmap_ptr, i, bn); }
      } else if (rkind == SC_SORT_BOOL) {
        ok = sc_bvp_check_bool_core(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, i, bn);
        if (ok == 0ULL) { ok = sc_bvp_check_bv_pred(prob_ptr, prog_ptr, tmap_ptr, i, bn); }
      }
      if (ok == 0ULL) { return 0ULL; }
    }
    i = i + 1ULL;
  }
  u64 cur = root;
  u64 budget = n_bnodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    u64 lhs = sc_bvp_get_arg(prog_ptr, cur, (u64)BV_OP_GATE_AND, 1ULL, 0ULL);
    if (lhs != SC_NONE_ID) {
      u64 rhs = sc_bvp_get_arg(prog_ptr, cur, (u64)BV_OP_GATE_AND, 1ULL, 1ULL);
      if (sc_bvp_justify_conj(state_ptr, soff, prog_ptr, tail_ptr, rhs) == 0ULL) { return 0ULL; }
      cur = lhs;
    } else {
      return sc_bvp_justify_conj(state_ptr, soff, prog_ptr, tail_ptr, cur);
    }
  }
  return 0ULL;
}

u64 sc_check_sub_art(u64 state_ptr, u64 step_idx) {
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
  if (opc != SC_STEP_SUB_ART || flags != 0ULL || na != 2ULL) { return 0ULL; }
  if (concl >= st->n_prob_nodes || st->sub_work_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_check_prob_typed(prob_ptr, st->n_prob_nodes) == 0ULL) { return 0ULL; }
  u64 aoff = soff + (4ULL + np) * 4ULL;
  u64 prog_off = sc_rd32(cert_ptr, aoff);
  u64 prog_len = sc_rd32(cert_ptr, aoff + 4ULL);
  if (prog_off > aux_bytes || prog_len > aux_bytes - prog_off) { return 0ULL; }
  u64 tail_off = sc_align8(prog_off + prog_len);
  if (tail_off > aux_bytes || 16ULL > aux_bytes - tail_off) { return 0ULL; }
  u64 prog_ptr = cert_ptr + aux_base + prog_off;
  u64 tail_ptr = cert_ptr + aux_base + tail_off;
  if (prog_ptr == 0ULL) { return 0ULL; }
  u64 n_vmap = sc_rd32(tail_ptr, 0ULL);
  u64 n_tmap = sc_rd32(tail_ptr, 4ULL);
  u64 lrat_off = sc_rd32(tail_ptr, 8ULL);
  u64 lrat_len = sc_rd32(tail_ptr, 12ULL);
  if (n_vmap > SC_MAX_COUNT || n_tmap > st->n_prob_nodes) { return 0ULL; }
  if (16ULL + (n_vmap + n_tmap) * 4ULL > aux_bytes - tail_off) { return 0ULL; }
  if (lrat_off > aux_bytes || lrat_len > aux_bytes - lrat_off) { return 0ULL; }
  if (!bv_validate(prog_ptr, prog_len)) { return 0ULL; }
  if (sc_bv_lower_verify(state_ptr, soff, prog_ptr, tail_ptr) == 0ULL) { return 0ULL; }
  u64 work_ptr = st->work_ptr + st->sub_work_off;
  u64 work_cap = st->sub_work_len;
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + BV_HDR_BYTES) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  if (!bv_init_workspace(work_base, work_base, avail, prog_ptr)) { return 0ULL; }
  if (!bv_eval_program(work_base)) { return 0ULL; }
  BVHdr *h = (BVHdr *)work_base;
  u32 root_lit = ((u32 *)h->slice_off_ptr)[h->root_node];
  if (root_lit == 0u) { return 1ULL; }
  if (root_lit == 1u) { return 0ULL; }
  h->marks_ptr = h->aig_ptr + ((u64)h->aig_len << 3ULL);
  if (h->marks_ptr > h->work_end || (u64)h->aig_len > h->work_end - h->marks_ptr) {
    return 0ULL;
  }
  bv_coi_mark(work_base, root_lit);
  if (!bv_dimacs_write(work_base, root_lit)) { return 0ULL; }
  u64 dstart = h->dimacs_start;
  u64 dlen = (u64)h->dimacs_len;
  u64 kcap = dstart - work_base;
  u64 lrat_ptr = cert_ptr + aux_base + lrat_off;
  return lrat_check_bytes(dstart, dlen, lrat_ptr, lrat_len, work_base, kcap);
}
"

/-- Closed standalone function list (`lratBytesFns` 8 + `bbCoreFns` 63 + `Validate.fns` +
`sub_art_fns`) with zero external dependencies for standalone verification & testing. -/
def subArtStandaloneFns : List Fn :=
  lratBytesFns ++ bbCoreFns ++ Validate.fns ++ sub_art_fns

/-- Closed, acyclic, zero-extern, zero-exit standalone module for `sc_check_sub_art`. -/
def subArtStandaloneModule : Module :=
  { fns := subArtStandaloneFns, externs := [], exits := [] }

end -- @[expose] public section

public section

theorem subArtStandaloneModule_checkAcyclic :
    subArtStandaloneModule.checkAcyclic = true := by
  sundance_kernel_rfl

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem subArtNewFns_wf : ∀ f ∈ Validate.fns ++ sub_art_fns, f.Wf :=
  append_wf Validate.fns_wf fns_wf

end

end LeanQbe.T.Examples.Sundance.Check.SubArt
