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
# CEC v2 Exhaustive 64-Bit Cut-Cone Truth-Table Simulation (`Cec/Src/ConeSim.lean`)

Implements `cec_sim_fns` (`4` C0 functions, `0` stack arrays, `<= 6` args each):
- `cec_sim_cut_word`: 64-bit truth-table pattern word for cut input `j < 12` in chunk `chunk`.
- `cec_sim_map_cut_cone`: maps `0 -> 0`, cut nodes `1 .. n_cut`, and topological cone gates.
- `cec_sim_chunk`: evaluates one 64-pattern chunk in `cx->dimacs_buf` (`0` extra stack).
- `cec_check_equiv_sim`: `OP_EQUIV_SIM` handler (`k <= 12`, `2^(max(k,6)-6)` chunks).

Strictly data-pure (`0` proof/spec/lemma/ISA/LRAT/ARiSCA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

cec_c0! cec_sim "
#include \"cec_internal.h\"

extern cec_bool_u32 cec_hint_u32(CecCtx *cx);
extern u32 cec_subst_lit(const u32 *subst, u32 l);
extern bool cec_read_cone(CecCtx *cx, u32 n_cone);
extern void cec_clear_local(CecCtx *cx, u32 nv);

u64 cec_sim_cut_word(u32 j, u32 chunk) {
  if (j == 0u) { return 0xAAAAAAAAAAAAAAAAULL; }
  if (j == 1u) { return 0xCCCCCCCCCCCCCCCCULL; }
  if (j == 2u) { return 0xF0F0F0F0F0F0F0F0ULL; }
  if (j == 3u) { return 0xFF00FF00FF00FF00ULL; }
  if (j == 4u) { return 0xFFFF0000FFFF0000ULL; }
  if (j == 5u) { return 0xFFFFFFFF00000000ULL; }
  u32 bit = (chunk >> (j - 6u)) & 1u;
  return (bit != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
}

cec_bool_u32 cec_sim_map_cut_cone(CecCtx *cx, u32 n_cut, u32 n_cone) {
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 *l2n = (u32 *)cx->local_to_node;
  n2l[0] = 0u; l2n[0] = 0u;
  u32 nv = 1u;
  u32 i = 0u;
  bool ok = false; u32 nd = 0u;
  while (i < n_cut) {
    C0_TIE2(ok, nd, cec_hint_u32(cx));
    if (!ok || nd == 0u || nd >= cx->new_len || n2l[nd] != CEC_NONE) {
      cec_clear_local(cx, nv); return C0_TUP2(cec_bool_u32, false, 0u);
    }
    n2l[nd] = nv; l2n[nv] = nd; nv = nv + 1u; i = i + 1u;
  }
  if (!cec_read_cone(cx, n_cone)) {
    cec_clear_local(cx, nv); return C0_TUP2(cec_bool_u32, false, 0u);
  }
  u64 *aig = (u64 *)cx->new_aig;
  u32 *cone = (u32 *)cx->cone_buf;
  i = 0u;
  while (i < n_cone) {
    nd = cone[i];
    if (n2l[nd] != CEC_NONE) {
      cec_clear_local(cx, nv); return C0_TUP2(cec_bool_u32, false, 0u);
    }
    u64 g = aig[nd];
    u32 l0 = (u32)(g & 0xFFFFFFFFULL); u32 l1 = (u32)(g >> 32);
    if (n2l[l0 >> 1] == CEC_NONE || n2l[l1 >> 1] == CEC_NONE) {
      cec_clear_local(cx, nv); return C0_TUP2(cec_bool_u32, false, 0u);
    }
    n2l[nd] = nv; l2n[nv] = nd; nv = nv + 1u; i = i + 1u;
  }
  return C0_TUP2(cec_bool_u32, true, nv);
}

bool cec_sim_chunk(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cut, u32 n_cone, u32 chunk) {
  u64 *val = (u64 *)cx->dimacs_buf;
  u64 *aig = (u64 *)cx->new_aig;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 *cone = (u32 *)cx->cone_buf;
  val[0] = 0ULL;
  u32 j = 0u;
  while (j < n_cut) {
    val[1u + j] = cec_sim_cut_word(j, chunk);
    j = j + 1u;
  }
  u32 i = 0u;
  while (i < n_cone) {
    u32 nd = cone[i];
    u64 g = aig[nd];
    u32 l0 = (u32)(g & 0xFFFFFFFFULL); u32 l1 = (u32)(g >> 32);
    u64 m0 = ((l0 & 1u) != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    u64 m1 = ((l1 & 1u) != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    val[1u + n_cut + i] = (val[n2l[l0 >> 1]] ^ m0) & (val[n2l[l1 >> 1]] ^ m1);
    i = i + 1u;
  }
  u64 ml = ((lhs & 1u) != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
  u64 mr = ((rhs & 1u) != 0u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
  return (val[n2l[lhs >> 1]] ^ ml) == (val[n2l[rhs >> 1]] ^ mr);
}

bool cec_check_equiv_sim(CecCtx *cx, u32 target, u32 ref_lit, u32 flags, u32 n_cut, u32 n_cone) {
  if (flags > 1u || target <= cx->n_pi || target >= cx->cur) { return false; }
  if (n_cut > CEC_SIM_MAX_CUT) { return false; }
  u64 nv64 = 1ULL + (u64)n_cut + (u64)n_cone;
  if (nv64 > (u64)cx->new_len || nv64 * 8ULL > (u64)cx->dimacs_cap) { return false; }
  u32 *sub = (u32 *)cx->subst;
  u32 lhs = sub[target];
  u32 r_w = ref_lit;
  if (flags == 1u) {
    if ((ref_lit >> 1) >= cx->cur) { return false; }
    r_w = cec_subst_lit(sub, ref_lit);
  } else {
    if ((ref_lit >> 1) >= cx->new_len) { return false; }
  }
  bool ok = false; u32 nv = 0u;
  C0_TIE2(ok, nv, cec_sim_map_cut_cone(cx, n_cut, n_cone));
  if (!ok) { return false; }
  u32 *n2l = (u32 *)cx->node_to_local;
  if (n2l[lhs >> 1] == CEC_NONE || n2l[r_w >> 1] == CEC_NONE) {
    cec_clear_local(cx, nv); return false;
  }
  u32 n_chunks = (n_cut <= 6u) ? 1u : (1u << (n_cut - 6u));
  u32 c = 0u;
  while (c < n_chunks) {
    if (!cec_sim_chunk(cx, lhs, r_w, n_cut, n_cone, c)) {
      cec_clear_local(cx, nv); return false;
    }
    c = c + 1u;
  }
  cec_clear_local(cx, nv);
  sub[target] = r_w;
  return true;
}
"

theorem cec_sim_cut_word_wf : Func.Wf cec_sim_cut_word_body := by cec_wf_reify
theorem cec_sim_map_cut_cone_wf : Func.Wf cec_sim_map_cut_cone_body := by cec_wf_reify
theorem cec_sim_chunk_wf : Func.Wf cec_sim_chunk_body := by cec_wf_reify
theorem cec_check_equiv_sim_wf : Func.Wf cec_check_equiv_sim_body := by cec_wf_reify

end

end LeanQbe.T.Examples.Cec.Src.ConeSim
