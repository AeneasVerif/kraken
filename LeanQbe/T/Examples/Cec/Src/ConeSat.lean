/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.Src.Header
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Header

/-!
# CEC v2 Cone Renumbering, Kitten Fast Path & Kissat Fallback (`Cec/Src/ConeSat.lean`)

Implements `cec_cone_fns` (`13` C0 functions, `0` LRAT, `0` ARiSCA):
- Stamp-free `O(|cone|)` local cone variable mapping (`cec_map_local`, `cec_clear_local`,
  `cec_assign_cone_vars`).
- Tier 1 Kitten fast path (`cec_init_kitten`, `cec_fill_gate_lits`,
  `cec_cone_refute_kitten`).
- Tier 2 verified Kissat fallback via Bitblast leaf writers (`cec_cone_dimacs_bytes`,
  `cec_write_cone_dimacs`, `cec_cone_refute_kissat`).
- Unified refutation and `EQUIV_SAT` / `OUTPUT_SAT` handlers (`cec_cone_refute`,
  `cec_check_equiv_sat`, `cec_fold_miter_xor`, `cec_check_output_sat`).

Strictly data-pure (`0` proof/spec/lemma/ISA/LRAT/ARiSCA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

cec_c0! cec_cone "
#include \"cec_internal.h\"

extern u32 cec_subst_lit(const u32 *subst, u32 l);
extern bool cec_read_cone(CecCtx *cx, u32 n_cone);
extern u32 cec_mk_and(CecCtx *cx, u32 lhs, u32 rhs);
extern u32 cec_aig_xor(CecCtx *cx, u32 a, u32 b);
extern u32 cec_aig_or(CecCtx *cx, u32 a, u32 b);

extern u64 bv_dec_len(u32 v);
extern u64 bv_lit_bytes(u32 lit);
extern u64 bv_write_lit(u64 p, u32 lit);
extern u64 bv_write_dimacs_hdr(u64 p, u32 mv, u32 nc);
extern u64 bv_write_clause_end(u64 p);

extern u64 kissat_init_workspace(u64 cnf_ptr, u64 cnf_end,
                                 u64 work_base, u64 avail, u64 fuel);
extern u64 kitten_max_vars(u64 cap);
extern void kitten_init(u64 h, u32 nv);
extern bool kitten_add_clause(u64 h, u32 *lits, u32 sz);
extern u64 kitten_solve(u64 h, u64 tick_lim);
extern u64 kissat_solve_bytes(u64 cnf_ptr, u64 cnf_len,
                              u64 work_ptr, u64 work_cap, u64 fuel);

cec_u32_u32 cec_map_local(CecCtx *cx, u32 lit, u32 nv) {
  u32 nd = lit >> 1;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 v = n2l[nd];
  if (v == CEC_NONE) {
    v = nv;
    n2l[nd] = v;
    u32 *l2n = (u32 *)cx->local_to_node;
    l2n[v] = nd;
    nv = nv + 1u;
  }
  return C0_TUP2(cec_u32_u32, (v << 1) | (lit & 1u), nv);
}

void cec_clear_local(CecCtx *cx, u32 nv) {
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 *l2n = (u32 *)cx->local_to_node;
  u32 i = 0u;
  while (i < nv) {
    n2l[l2n[i]] = CEC_NONE;
    i = i + 1u;
  }
}

cec_bool_u32 cec_assign_cone_vars(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone) {
  u32 *cone = (u32 *)cx->cone_buf;
  u64 *aig = (u64 *)cx->new_aig;
  u32 nv = 0u;
  u32 loc = 0u;
  u32 i = 0u;
  while (i < n_cone) {
    u32 nd = cone[i];
    u64 gate = aig[nd];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    if (l0 < 2u || l1 < 2u || (l0 >> 1) >= nd || (l1 >> 1) >= nd) {
      cec_clear_local(cx, nv);
      return C0_TUP2(cec_bool_u32, false, 0u);
    }
    C0_TIE2(loc, nv, cec_map_local(cx, nd << 1, nv));
    i = i + 1u;
  }
  i = 0u;
  while (i < n_cone) {
    u64 gate = aig[cone[i]];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    C0_TIE2(loc, nv, cec_map_local(cx, l0, nv));
    C0_TIE2(loc, nv, cec_map_local(cx, l1, nv));
    i = i + 1u;
  }
  C0_TIE2(loc, nv, cec_map_local(cx, lhs, nv));
  if (rhs >= 2u) {
    C0_TIE2(loc, nv, cec_map_local(cx, rhs, nv));
  }
  return C0_TUP2(cec_bool_u32, true, nv);
}

bool cec_init_kitten(CecCtx *cx) {
  u64 sub_avail = cx->work_end - cx->sub_work;
  if (sub_avail < CEC_KITTEN_MIN_AVAIL) {
    cx->kitten_ok = 0u;
    cx->kitten_max_v = 0u;
    return false;
  }
  u8 *p = (u8 *)cx->dimacs_buf;
  p[0] = (u8)112; p[1] = (u8)32; p[2] = (u8)99; p[3] = (u8)110; p[4] = (u8)102;
  p[5] = (u8)32;  p[6] = (u8)49; p[7] = (u8)32; p[8] = (u8)48;  p[9] = (u8)10;
  u64 hdr = kissat_init_workspace(cx->dimacs_buf, cx->dimacs_buf + 10ULL,
                                  cx->sub_work, sub_avail, 1000000ULL);
  if (hdr == 0ULL) {
    cx->kitten_ok = 0u;
    cx->kitten_max_v = 0u;
    return false;
  }
  u64 scr_cap = *(u64 *)(hdr + CEC_KISSAT_SCRCAP_OFF);
  u64 mv = kitten_max_vars(scr_cap);
  if (mv == 0ULL) {
    cx->kitten_ok = 0u;
    cx->kitten_max_v = 0u;
    return false;
  }
  cx->kissat_hdr = hdr;
  cx->kitten_max_v = (u32)mv;
  cx->kitten_ok = 1u;
  return true;
}

void cec_fill_gate_lits(const u64 *aig, const u32 *n2l, u32 nd, u32 *lits) {
  u64 gate = aig[nd];
  u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
  u32 l1 = (u32)(gate >> 32);
  u32 o_loc = n2l[nd] << 1;
  u32 a_loc = (n2l[l0 >> 1] << 1) | (l0 & 1u);
  u32 b_loc = (n2l[l1 >> 1] << 1) | (l1 & 1u);
  lits[0] = o_loc ^ 1u;
  lits[1] = a_loc;
  lits[2] = b_loc;
}

bool cec_cone_refute_kitten(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u32 nv, u64 tick_lim) {
  if (cx->kitten_ok == 0u || nv == 0u || nv > cx->kitten_max_v || nv > CEC_K6_MAX_V) {
    return false;
  }
  u64 kh = cx->kissat_hdr;
  *(u64 *)(kh + CEC_KISSAT_FUEL_OFF) = CEC_KITTEN_QUERY_FUEL;
  u32 *gu = (u32 *)(*(u64 *)(kh + CEC_KISSAT_GLUE_USED_OFF));
  gu[33] = 0xFFFFFFFFu;
  kitten_init(kh, nv);
  u32 *lits = (u32 *)cx->lits_buf;
  u32 *cone = (u32 *)cx->cone_buf;
  u64 *aig = (u64 *)cx->new_aig;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 i = 0u;
  while (i < n_cone) {
    cec_fill_gate_lits(aig, n2l, cone[i], lits);
    u32 al = lits[1];
    u32 bl = lits[2];
    if (!kitten_add_clause(kh, lits, 2u)) { return false; }
    lits[1] = bl;
    if (!kitten_add_clause(kh, lits, 2u)) { return false; }
    lits[0] = lits[0] ^ 1u; lits[1] = al ^ 1u; lits[2] = bl ^ 1u;
    if (!kitten_add_clause(kh, lits, 3u)) { return false; }
    i = i + 1u;
  }
  u32 tl = (n2l[lhs >> 1] << 1) | (lhs & 1u);
  if (rhs <= 1u) {
    lits[0] = tl ^ (rhs & 1u);
    if (!kitten_add_clause(kh, lits, 1u)) { return false; }
    return kitten_solve(kh, tick_lim) == CEC_ACCEPT;
  }
  u32 rl = (n2l[rhs >> 1] << 1) | (rhs & 1u);
  lits[0] = tl; lits[1] = rl;
  if (!kitten_add_clause(kh, lits, 2u)) { return false; }
  lits[0] = tl ^ 1u; lits[1] = rl ^ 1u;
  if (!kitten_add_clause(kh, lits, 2u)) { return false; }
  return kitten_solve(kh, tick_lim) == CEC_ACCEPT;
}

u64 cec_cone_dimacs_bytes(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u32 nv) {
  u32 nc = 3u * n_cone + 2u;
  if (rhs <= 1u) { nc = 3u * n_cone + 1u; }
  u64 total = 8ULL + bv_dec_len(nv) + bv_dec_len(nc);
  u32 *cone = (u32 *)cx->cone_buf;
  u64 *aig = (u64 *)cx->new_aig;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 i = 0u;
  while (i < n_cone) {
    u32 nd = cone[i];
    u64 gate = aig[nd];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    u32 o_loc = n2l[nd] << 1;
    u32 a_loc = (n2l[l0 >> 1] << 1) | (l0 & 1u);
    u32 b_loc = (n2l[l1 >> 1] << 1) | (l1 & 1u);
    total = total + bv_lit_bytes(o_loc ^ 1u) + bv_lit_bytes(a_loc) + 2ULL;
    total = total + bv_lit_bytes(o_loc ^ 1u) + bv_lit_bytes(b_loc) + 2ULL;
    total = total + bv_lit_bytes(o_loc) + bv_lit_bytes(a_loc ^ 1u) +
            bv_lit_bytes(b_loc ^ 1u) + 2ULL;
    i = i + 1u;
  }
  u32 tl = (n2l[lhs >> 1] << 1) | (lhs & 1u);
  if (rhs <= 1u) {
    return total + bv_lit_bytes(tl ^ (rhs & 1u)) + 2ULL;
  }
  u32 rl = (n2l[rhs >> 1] << 1) | (rhs & 1u);
  return total + bv_lit_bytes(tl) + bv_lit_bytes(rl) + 2ULL +
         bv_lit_bytes(tl ^ 1u) + bv_lit_bytes(rl ^ 1u) + 2ULL;
}

u64 cec_write_cone_dimacs(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u32 nv) {
  u32 nc = 3u * n_cone + 2u;
  if (rhs <= 1u) { nc = 3u * n_cone + 1u; }
  u64 p = bv_write_dimacs_hdr(cx->dimacs_buf, nv, nc);
  u32 *cone = (u32 *)cx->cone_buf;
  u64 *aig = (u64 *)cx->new_aig;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 i = 0u;
  while (i < n_cone) {
    u32 nd = cone[i];
    u64 gate = aig[nd];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    u32 o_loc = n2l[nd] << 1;
    u32 a_loc = (n2l[l0 >> 1] << 1) | (l0 & 1u);
    u32 b_loc = (n2l[l1 >> 1] << 1) | (l1 & 1u);
    p = bv_write_clause_end(bv_write_lit(bv_write_lit(p, o_loc ^ 1u), a_loc));
    p = bv_write_clause_end(bv_write_lit(bv_write_lit(p, o_loc ^ 1u), b_loc));
    p = bv_write_lit(bv_write_lit(bv_write_lit(p, o_loc), a_loc ^ 1u), b_loc ^ 1u);
    p = bv_write_clause_end(p);
    i = i + 1u;
  }
  u32 tl = (n2l[lhs >> 1] << 1) | (lhs & 1u);
  if (rhs <= 1u) {
    p = bv_write_clause_end(bv_write_lit(p, tl ^ (rhs & 1u)));
    return p - cx->dimacs_buf;
  }
  u32 rl = (n2l[rhs >> 1] << 1) | (rhs & 1u);
  p = bv_write_clause_end(bv_write_lit(bv_write_lit(p, tl), rl));
  p = bv_write_clause_end(bv_write_lit(bv_write_lit(p, tl ^ 1u), rl ^ 1u));
  return p - cx->dimacs_buf;
}

bool cec_cone_refute_kissat(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u32 nv) {
  u64 need = cec_cone_dimacs_bytes(cx, lhs, rhs, n_cone, nv);
  if (need > (u64)cx->dimacs_cap) { return false; }
  u64 len = cec_write_cone_dimacs(cx, lhs, rhs, n_cone, nv);
  if (len != need) { return false; }
  cx->kitten_ok = 0u;
  cx->kitten_max_v = 0u;
  u64 res = kissat_solve_bytes(cx->dimacs_buf, len,
                               cx->sub_work, cx->work_end - cx->sub_work, cx->sat_fuel);
  (void)cec_init_kitten(cx);
  return res == CEC_ACCEPT;
}

bool cec_cone_refute(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u64 tick_lim) {
  if (lhs == rhs) { return true; }
  if (lhs == (rhs ^ 1u)) { return false; }
  u32 a = lhs;
  u32 b = rhs;
  if (a < 2u) { a = rhs; b = lhs; }
  if (a < 2u || (a >> 1) >= cx->new_len) { return false; }
  if (b >= 2u && (b >> 1) >= cx->new_len) { return false; }
  bool ok = false;
  u32 nv = 0u;
  C0_TIE2(ok, nv, cec_assign_cone_vars(cx, a, b, n_cone));
  if (!ok) { return false; }
  bool refuted = cec_cone_refute_kitten(cx, a, b, n_cone, nv, tick_lim);
  if (!refuted) {
    refuted = cec_cone_refute_kissat(cx, a, b, n_cone, nv);
  }
  cec_clear_local(cx, nv);
  return refuted;
}

bool cec_check_equiv_sat(CecCtx *cx, u32 target, u32 ref_lit, u32 flags, u32 n_cone) {
  if (target <= cx->n_pi || target >= cx->cur) { return false; }
  u32 ref_is_orig = flags & 1u;
  u64 tick_lim = (u64)(flags >> 1);
  if (tick_lim == 0ULL) { tick_lim = CEC_K6_TICK_LIM; }
  else if (tick_lim > CEC_K6_TICK_MAX) { tick_lim = CEC_K6_TICK_MAX; }
  u32 r_w = 0u;
  u32 *sub = (u32 *)cx->subst;
  if (ref_is_orig == 0u) {
    if ((ref_lit >> 1) >= cx->new_len) { return false; }
    r_w = ref_lit;
  } else {
    if ((ref_lit >> 1) >= cx->cur) { return false; }
    r_w = cec_subst_lit(sub, ref_lit);
  }
  if (!cec_read_cone(cx, n_cone)) { return false; }
  u32 t_w = sub[target];
  if (!cec_cone_refute(cx, t_w, r_w, n_cone, tick_lim)) { return false; }
  sub[target] = r_w;
  return true;
}

u32 cec_fold_miter_xor(CecCtx *cx) {
  u64 *opairs = (u64 *)cx->out_pairs;
  u32 *sub = (u32 *)cx->subst;
  u32 acc = 0u;
  u32 j = 0u;
  while (j < cx->n_out) {
    u64 pair = opairs[j];
    u32 ol = (u32)(pair & 0xFFFFFFFFULL);
    u32 or_ = (u32)(pair >> 32);
    u32 nl = cec_subst_lit(sub, ol);
    u32 nr = cec_subst_lit(sub, or_);
    u32 x = cec_aig_xor(cx, nl, nr);
    if (x == CEC_NONE) { return CEC_NONE; }
    acc = cec_aig_or(cx, acc, x);
    if (acc == CEC_NONE) { return CEC_NONE; }
    j = j + 1u;
  }
  return acc;
}

bool cec_check_output_sat(CecCtx *cx, u32 n_cone) {
  if (cx->cur != cx->orig_len || cx->out_ok != 0u || cx->cex_found != 0u) { return false; }
  u32 acc = cec_fold_miter_xor(cx);
  if (acc == CEC_NONE) { return false; }
  if (!cec_read_cone(cx, n_cone)) { return false; }
  if (!cec_cone_refute(cx, acc, 0u, n_cone, CEC_K6_TICK_LIM)) { return false; }
  cx->out_ok = 1u;
  return true;
}
"

theorem cec_map_local_wf : Func.Wf cec_map_local_body := by cec_wf_reify
theorem cec_clear_local_wf : Func.Wf cec_clear_local_body := by cec_wf_reify
theorem cec_assign_cone_vars_wf : Func.Wf cec_assign_cone_vars_body := by cec_wf_reify
theorem cec_init_kitten_wf : Func.Wf cec_init_kitten_body := by cec_wf_reify
theorem cec_fill_gate_lits_wf : Func.Wf cec_fill_gate_lits_body := by cec_wf_reify
theorem cec_cone_refute_kitten_wf : Func.Wf cec_cone_refute_kitten_body := by cec_wf_reify
theorem cec_cone_dimacs_bytes_wf : Func.Wf cec_cone_dimacs_bytes_body := by cec_wf_reify
theorem cec_write_cone_dimacs_wf : Func.Wf cec_write_cone_dimacs_body := by cec_wf_reify
theorem cec_cone_refute_kissat_wf : Func.Wf cec_cone_refute_kissat_body := by cec_wf_reify
theorem cec_cone_refute_wf : Func.Wf cec_cone_refute_body := by cec_wf_reify
theorem cec_check_equiv_sat_wf : Func.Wf cec_check_equiv_sat_body := by cec_wf_reify
theorem cec_fold_miter_xor_wf : Func.Wf cec_fold_miter_xor_body := by cec_wf_reify
theorem cec_check_output_sat_wf : Func.Wf cec_check_output_sat_body := by cec_wf_reify

end

end LeanQbe.T.Examples.Cec.Src.ConeSat
