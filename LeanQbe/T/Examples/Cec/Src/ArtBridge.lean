/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.Src.Header
import LeanQbe.T.Examples.Cec.Src.HeaderElab
import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Header
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# CEC v2 Bundled Certificate-Opaque ARiSCA Cut-Cone Bridge (`Cec/Src/ArtBridge.lean`)

Implements the 48-byte `CecHybDesc` header (`c0_header! "cec_hybrid.h"`, `#include "arisca_full.h"`)
and the `14` C0 functions (`cec_art_fns`, `<= 6` args each) connecting CEC v2
directly to the unmodified bundled WasmFull ARiSCA checker `arisca_full_solve_and_check_aig`
with zero `CecCtx` layout churn and zero `.art` visibility:
- Cut-cone extraction & commit helpers: `cec_art_read_pairs`, `cec_art_map_cut`,
  `cec_art_build_cone`, `cec_art_map_olit`, `cec_art_read_targets`, `cec_art_commit`,
  `cec_art_read_aux`, `cec_art_read_aux_olits`.
- Cut-cone orchestrators, re-strash & hybrid wrappers: `cec_check_equiv_art_cut`,
  `cec_check_equiv_art_cut_aux`, `cec_re_strash`, `cec_exec_hint_op_hybrid`,
  `cec_run_ctx_hybrid`, `cec_check_bytes_hybrid`.

Every failure exit restores `LocalClearInv` via `cec_clear_local`; `I = 0` (`n_cut = 0`) is legal.
Strictly data-pure (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.ArtBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

/-! ## 1. Hybrid Descriptor Constants & Header (`c0_header! "cec_hybrid.h"`) -/

def cecMaxArtWidth : Nat := 128
def cecHybDescBytes : Nat := 48

c0_header! "cec_hybrid.h" "
#include \"arisca_full.h\"

#define CEC_MAX_ART_WIDTH  128u
#define CEC_HYB_DESC_BYTES 48ULL

typedef struct {
  u64 work_ptr;
  u64 work_cap;
  u64 ar_work_ptr;
  u64 ar_work_cap;
  u64 wasm_fuel;
  u64 reserved;
} CecHybDesc;

_Static_assert(sizeof(CecHybDesc) == 48, \"CecHybDesc must be 48 bytes\");
_Static_assert(offsetof(CecHybDesc, work_ptr) == 0, \"CecHybDesc.work_ptr offset\");
_Static_assert(offsetof(CecHybDesc, work_cap) == 8, \"CecHybDesc.work_cap offset\");
_Static_assert(offsetof(CecHybDesc, ar_work_ptr) == 16, \"CecHybDesc.ar_work_ptr offset\");
_Static_assert(offsetof(CecHybDesc, ar_work_cap) == 24, \"CecHybDesc.ar_work_cap offset\");
_Static_assert(offsetof(CecHybDesc, wasm_fuel) == 32, \"CecHybDesc.wasm_fuel offset\");
_Static_assert(offsetof(CecHybDesc, reserved) == 40, \"CecHybDesc.reserved offset\");
"

/-! ## 2. Certificate-Opaque ARiSCA Cut-Cone & Hybrid Driver C0 Functions (`cec_art_fns`) -/

cec_c0! cec_art "
#include \"cec_internal.h\"
#include \"cec_hybrid.h\"

extern cec_bool_u32 cec_hint_u32(CecCtx *cx);
extern u32 cec_subst_lit(const u32 *subst, u32 l);
extern u32 cec_mk_and(CecCtx *cx, u32 lhs, u32 rhs);
extern bool cec_read_cone(CecCtx *cx, u32 n_cone);
extern void cec_clear_local(CecCtx *cx, u32 nv);
extern bool cec_exec_hint_op(CecCtx *cx);
extern u64 cec_init_ctx(u64 work_ptr, u64 work_cap,
                        u64 prob_ptr, u64 prob_len,
                        u64 hints_ptr, u64 hints_len);
extern u64 cec_run_ctx(CecCtx *cx);
extern u64 arisca_full_solve_and_check_aig(u64 desc_ptr, u64 spec, u64 vm_ctx,
                                           u64 fuel, u64 work_ptr, u64 work_len);

cec_bool_u32 cec_art_read_pairs(CecCtx *cx, u64 pairs, u32 w) {
  if (w == 0u || w > CEC_MAX_ART_WIDTH) {
    return C0_TUP2(cec_bool_u32, false, 0u);
  }
  u32 *ps = (u32 *)pairs;
  u32 n = 2u * w;
  u32 j = 0u;
  bool ok = false;
  u32 lit = 0u;
  while (j < n) {
    C0_TIE2(ok, lit, cec_hint_u32(cx));
    if (!ok || (lit >> 1) >= cx->new_len) {
      return C0_TUP2(cec_bool_u32, false, 0u);
    }
    ps[j] = lit;
    j = j + 1u;
  }
  return C0_TUP2(cec_bool_u32, true, n);
}

cec_bool_u32 cec_art_map_cut(CecCtx *cx, u32 n_cut) {
  if (n_cut >= cx->new_len) {
    return C0_TUP2(cec_bool_u32, false, 0u);
  }
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 *l2n = (u32 *)cx->local_to_node;
  n2l[0] = 0u;
  l2n[0] = 0u;
  u32 nv = 1u;
  u32 k = 0u;
  bool ok = false;
  u32 nd = 0u;
  while (k < n_cut) {
    C0_TIE2(ok, nd, cec_hint_u32(cx));
    if (!ok || nd == 0u || nd >= cx->new_len || n2l[nd] != CEC_NONE) {
      cec_clear_local(cx, nv);
      return C0_TUP2(cec_bool_u32, false, 0u);
    }
    n2l[nd] = nv;
    l2n[nv] = nd;
    nv = nv + 1u;
    k = k + 1u;
  }
  return C0_TUP2(cec_bool_u32, true, nv);
}

cec_bool_u32 cec_art_build_cone(CecCtx *cx, u64 aig_ptr, u32 n_cone, u32 nv) {
  if (n_cone > cx->new_len - nv) {
    cec_clear_local(cx, nv);
    return C0_TUP2(cec_bool_u32, false, 0u);
  }
  u64 *aig = (u64 *)aig_ptr;
  u32 z = 0u;
  while (z < nv) {
    aig[z] = 0ULL;
    z = z + 1u;
  }
  u32 *cone = (u32 *)cx->cone_buf;
  u64 *naig = (u64 *)cx->new_aig;
  u32 *n2l = (u32 *)cx->node_to_local;
  u32 *l2n = (u32 *)cx->local_to_node;
  u32 i = 0u;
  while (i < n_cone) {
    u32 nd = cone[i];
    if (n2l[nd] != CEC_NONE) {
      cec_clear_local(cx, nv);
      return C0_TUP2(cec_bool_u32, false, 0u);
    }
    u64 gate = naig[nd];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    u32 v0 = n2l[l0 >> 1];
    u32 v1 = n2l[l1 >> 1];
    if (v0 == CEC_NONE || v1 == CEC_NONE) {
      cec_clear_local(cx, nv);
      return C0_TUP2(cec_bool_u32, false, 0u);
    }
    u32 loc0 = (v0 << 1) | (l0 & 1u);
    u32 loc1 = (v1 << 1) | (l1 & 1u);
    aig[nv] = ((u64)loc0) | (((u64)loc1) << 32);
    n2l[nd] = nv;
    l2n[nv] = nd;
    nv = nv + 1u;
    i = i + 1u;
  }
  return C0_TUP2(cec_bool_u32, true, nv);
}

bool cec_art_map_olit(CecCtx *cx, u64 pairs, u64 olit, u32 w) {
  const u32 *ps = (const u32 *)pairs;
  u32 *ol = (u32 *)olit;
  const u32 *n2l = (const u32 *)cx->node_to_local;
  u32 n = 2u * w;
  u32 j = 0u;
  while (j < n) {
    u32 lit = ps[j];
    u32 v = n2l[lit >> 1];
    if (v == CEC_NONE) { return false; }
    ol[j] = (v << 1) | (lit & 1u);
    j = j + 1u;
  }
  return true;
}

bool cec_art_read_targets(CecCtx *cx, u64 pairs, u64 tgts, u32 w) {
  const u32 *ps = (const u32 *)pairs;
  u32 *ts = (u32 *)tgts;
  const u32 *sub = (const u32 *)cx->subst;
  u32 j = 0u;
  bool ok = false;
  u32 t = 0u;
  while (j < w) {
    C0_TIE2(ok, t, cec_hint_u32(cx));
    if (!ok || t <= cx->n_pi || t >= cx->cur) { return false; }
    if (sub[t] != ps[j]) { return false; }
    ts[j] = t;
    j = j + 1u;
  }
  return true;
}

void cec_art_commit(CecCtx *cx, u64 pairs, u64 tgts, u32 w) {
  const u32 *ps = (const u32 *)pairs;
  const u32 *ts = (const u32 *)tgts;
  u32 *sub = (u32 *)cx->subst;
  u32 j = 0u;
  while (j < w) {
    sub[ts[j]] = ps[w + j];
    j = j + 1u;
  }
}

bool cec_check_equiv_art_cut(CecCtx *cx, u64 hd_ptr, u32 op_len) {
  if (hd_ptr == 0ULL || cx->vm_ctx == 0ULL) { return false; }
  bool ok = false;
  u32 w = 0u; u32 n_cut = 0u; u32 n_cone = 0u;
  C0_TIE2(ok, w, cec_hint_u32(cx));      if (!ok) { return false; }
  C0_TIE2(ok, n_cut, cec_hint_u32(cx));  if (!ok) { return false; }
  C0_TIE2(ok, n_cone, cec_hint_u32(cx)); if (!ok) { return false; }
  if (w == 0u || w > CEC_MAX_ART_WIDTH) { return false; }
  u64 expect_len = 12ULL + 4ULL * (3ULL * (u64)w + (u64)n_cut + (u64)n_cone);
  if ((u64)op_len != expect_len) { return false; }
  if ((u64)n_cut + (u64)n_cone >= (u64)cx->new_len) { return false; }
  u64 tgts_bytes = (((u64)w + 1ULL) >> 1) * 8ULL;
  u64 aig_bytes = 8ULL * (1ULL + (u64)n_cut + (u64)n_cone);
  u64 need = 32ULL + 16ULL * (u64)w + tgts_bytes + aig_bytes;
  if (need > (u64)cx->dimacs_cap) { return false; }
  u64 desc_ptr = cx->dimacs_buf;
  u64 pairs_ptr = desc_ptr + 32ULL;
  u64 olit_ptr = pairs_ptr + 8ULL * (u64)w;
  u64 tgts_ptr = olit_ptr + 8ULL * (u64)w;
  u64 aig_ptr = tgts_ptr + tgts_bytes;
  u32 nv = 0u;
  C0_TIE2(ok, nv, cec_art_read_pairs(cx, pairs_ptr, w));
  if (!ok) { return false; }
  C0_TIE2(ok, nv, cec_art_map_cut(cx, n_cut));
  if (!ok) { return false; }
  if (!cec_read_cone(cx, n_cone)) { cec_clear_local(cx, nv); return false; }
  C0_TIE2(ok, nv, cec_art_build_cone(cx, aig_ptr, n_cone, nv));
  if (!ok) { return false; }
  bool ok_ol = cec_art_map_olit(cx, pairs_ptr, olit_ptr, w);
  cec_clear_local(cx, nv);
  if (!ok_ol) { return false; }
  if (!cec_art_read_targets(cx, pairs_ptr, tgts_ptr, w)) { return false; }
  ArAigDesc *desc = (ArAigDesc *)desc_ptr;
  desc->aig = (u64 *)aig_ptr;
  desc->olit = (u32 *)olit_ptr;
  desc->M = n_cut + n_cone;
  desc->I = n_cut;
  desc->A = n_cone;
  desc->O = 2u * w;
  const CecHybDesc *hd = (const CecHybDesc *)hd_ptr;
  u64 r = arisca_full_solve_and_check_aig(
    desc_ptr, 2ULL, cx->vm_ctx, cx->wasm_fuel, hd->ar_work_ptr, hd->ar_work_cap);
  if (r != CEC_ACCEPT) { return false; }
  cec_art_commit(cx, pairs_ptr, tgts_ptr, w);
  return true;
}

cec_bool_u32 cec_art_read_aux(CecCtx *cx, u64 aig_ptr, u32 n_aux, u32 nv) {
  u64 *aig = (u64 *)aig_ptr;
  u32 i = 0u;
  bool ok = false;
  u32 r0 = 0u;
  u32 r1 = 0u;
  while (i < n_aux) {
    C0_TIE2(ok, r0, cec_hint_u32(cx));
    if (!ok || (r0 >> 1) >= nv) { return C0_TUP2(cec_bool_u32, false, 0u); }
    C0_TIE2(ok, r1, cec_hint_u32(cx));
    if (!ok || (r1 >> 1) >= nv) { return C0_TUP2(cec_bool_u32, false, 0u); }
    aig[nv] = ((u64)r0) | (((u64)r1) << 32);
    nv = nv + 1u;
    i = i + 1u;
  }
  return C0_TUP2(cec_bool_u32, true, nv);
}

bool cec_art_read_aux_olits(CecCtx *cx, u64 pairs, u64 olit,
                            u32 w_lo, u32 w_hi, u32 nv) {
  const u32 *ps = (const u32 *)pairs;
  u32 *ol = (u32 *)olit;
  const u32 *n2l = (const u32 *)cx->node_to_local;
  u32 j = 0u;
  bool ok = false;
  u32 r = 0u;
  while (j < 2u * w_lo) {
    C0_TIE2(ok, r, cec_hint_u32(cx));
    if (!ok || (r >> 1) >= nv) { return false; }
    u32 dst = j;
    if (j >= w_lo) { dst = j + w_hi; }
    ol[dst] = r;
    j = j + 1u;
  }
  j = 0u;
  while (j < 2u * w_hi) {
    u32 lit = ps[j];
    u32 v = n2l[lit >> 1];
    if (v == CEC_NONE) { return false; }
    u32 dst = w_lo + j;
    if (j >= w_hi) { dst = 2u * w_lo + j; }
    ol[dst] = (v << 1) | (lit & 1u);
    j = j + 1u;
  }
  return true;
}

bool cec_check_equiv_art_cut_aux(CecCtx *cx, u64 hd_ptr, u32 op_len) {
  if (hd_ptr == 0ULL || cx->vm_ctx == 0ULL) { return false; }
  bool ok = false;
  u32 w_lo = 0u; u32 w_hi = 0u; u32 n_cut = 0u; u32 n_cone = 0u; u32 n_aux = 0u;
  C0_TIE2(ok, w_lo, cec_hint_u32(cx));   if (!ok) { return false; }
  C0_TIE2(ok, w_hi, cec_hint_u32(cx));   if (!ok) { return false; }
  C0_TIE2(ok, n_cut, cec_hint_u32(cx));  if (!ok) { return false; }
  C0_TIE2(ok, n_cone, cec_hint_u32(cx)); if (!ok) { return false; }
  C0_TIE2(ok, n_aux, cec_hint_u32(cx));  if (!ok) { return false; }
  if (w_hi == 0u || w_lo > CEC_MAX_ART_WIDTH || w_hi > CEC_MAX_ART_WIDTH ||
      w_lo + w_hi > CEC_MAX_ART_WIDTH) { return false; }
  u64 expect_len = 20ULL + 4ULL * (3ULL * (u64)w_hi + 2ULL * (u64)w_lo +
                                   (u64)n_cut + (u64)n_cone + 2ULL * (u64)n_aux);
  if ((u64)op_len != expect_len) { return false; }
  if ((u64)n_cut + (u64)n_cone >= (u64)cx->new_len) { return false; }
  u32 w_tot = w_lo + w_hi;
  u64 tgts_bytes = (((u64)w_hi + 1ULL) >> 1) * 8ULL;
  u64 aig_bytes = 8ULL * (1ULL + (u64)n_cut + (u64)n_cone + (u64)n_aux);
  u64 need = 32ULL + 8ULL * (u64)w_hi + 8ULL * (u64)w_tot + tgts_bytes + aig_bytes;
  if (need > (u64)cx->dimacs_cap) { return false; }
  u64 desc_ptr = cx->dimacs_buf;
  u64 pairs_ptr = desc_ptr + 32ULL;
  u64 olit_ptr = pairs_ptr + 8ULL * (u64)w_hi;
  u64 tgts_ptr = olit_ptr + 8ULL * (u64)w_tot;
  u64 aig_ptr = tgts_ptr + tgts_bytes;
  u32 nv = 0u;
  C0_TIE2(ok, nv, cec_art_read_pairs(cx, pairs_ptr, w_hi));
  if (!ok) { return false; }
  C0_TIE2(ok, nv, cec_art_map_cut(cx, n_cut));
  if (!ok) { return false; }
  if (!cec_read_cone(cx, n_cone)) { cec_clear_local(cx, nv); return false; }
  C0_TIE2(ok, nv, cec_art_build_cone(cx, aig_ptr, n_cone, nv));
  if (!ok) { return false; }
  u32 nv_tot = nv;
  C0_TIE2(ok, nv_tot, cec_art_read_aux(cx, aig_ptr, n_aux, nv));
  if (!ok) { cec_clear_local(cx, nv); return false; }
  bool ok_ol = cec_art_read_aux_olits(cx, pairs_ptr, olit_ptr, w_lo, w_hi, nv_tot);
  cec_clear_local(cx, nv);
  if (!ok_ol) { return false; }
  if (!cec_art_read_targets(cx, pairs_ptr, tgts_ptr, w_hi)) { return false; }
  ArAigDesc *desc = (ArAigDesc *)desc_ptr;
  desc->aig = (u64 *)aig_ptr;
  desc->olit = (u32 *)olit_ptr;
  desc->M = n_cut + n_cone + n_aux;
  desc->I = n_cut;
  desc->A = n_cone + n_aux;
  desc->O = 2u * w_tot;
  const CecHybDesc *hd = (const CecHybDesc *)hd_ptr;
  u64 r = arisca_full_solve_and_check_aig(
    desc_ptr, 2ULL, cx->vm_ctx, cx->wasm_fuel, hd->ar_work_ptr, hd->ar_work_cap);
  if (r != CEC_ACCEPT) { return false; }
  cec_art_commit(cx, pairs_ptr, tgts_ptr, w_hi);
  return true;
}

bool cec_re_strash(CecCtx *cx, u32 op_len) {
  if (op_len < 4u || (op_len & 3u) != 0u) { return false; }
  bool ok = false;
  u32 n_nodes = 0u;
  C0_TIE2(ok, n_nodes, cec_hint_u32(cx));
  if (!ok || n_nodes != ((op_len - 4u) >> 2)) { return false; }
  u64 *orig = (u64 *)cx->orig_aig;
  u32 *sub = (u32 *)cx->subst;
  u32 i = 0u;
  u32 g = 0u;
  while (i < n_nodes) {
    C0_TIE2(ok, g, cec_hint_u32(cx));
    if (!ok || g <= cx->n_pi || g >= cx->cur) { return false; }
    u64 gate = orig[g];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    u32 s0 = cec_subst_lit(sub, l0);
    u32 s1 = cec_subst_lit(sub, l1);
    u32 out = cec_mk_and(cx, s0, s1);
    if (out == CEC_NONE) { return false; }
    sub[g] = out;
    i = i + 1u;
  }
  return true;
}

bool cec_exec_hint_op_hybrid(CecCtx *cx, u64 hd) {
  if (cx->out_ok != 0u || cx->cex_found != 0u) { return false; }
  u64 saved_pos = cx->hints_pos;
  bool ok = false;
  u32 tag = 0u;
  u32 op_len = 0u;
  C0_TIE2(ok, tag, cec_hint_u32(cx));
  if (!ok) { return false; }
  C0_TIE2(ok, op_len, cec_hint_u32(cx));
  if (!ok) { return false; }
  if (tag == CEC_OP_EQUIV_ART_CUT) {
    return cec_check_equiv_art_cut(cx, hd, op_len);
  }
  if (tag == CEC_OP_RE_STRASH) {
    return cec_re_strash(cx, op_len);
  }
  if (tag == CEC_OP_EQUIV_ART_CUT_AUX) {
    return cec_check_equiv_art_cut_aux(cx, hd, op_len);
  }
  u64 saved_vm = cx->vm_ctx;
  u64 saved_fuel = cx->wasm_fuel;
  cx->hints_pos = saved_pos;
  bool res = cec_exec_hint_op(cx);
  cx->vm_ctx = saved_vm;
  cx->wasm_fuel = saved_fuel;
  return res;
}

u64 cec_run_ctx_hybrid(CecCtx *cx, u64 hd) {
  if (cx->hints_ptr == cx->hints_end) {
    return cec_run_ctx(cx);
  }
  u32 op_i = 0u;
  while (op_i < cx->n_ops) {
    if (!cec_exec_hint_op_hybrid(cx, hd)) { return CEC_REJECT; }
    op_i = op_i + 1u;
  }
  if (cx->hints_pos != cx->hints_end) { return CEC_REJECT; }
  if (cx->cex_found != 0u) { return CEC_SAT; }
  if (cx->out_ok != 0u) { return CEC_ACCEPT; }
  return CEC_REJECT;
}

u64 cec_check_bytes_hybrid(u64 prob_ptr, u64 prob_len,
                           u64 hints_ptr, u64 hints_len,
                           u64 vm_ctx, u64 hd_ptr) {
  if (hd_ptr == 0ULL) { return CEC_REJECT; }
  const CecHybDesc *hd = (const CecHybDesc *)hd_ptr;
  u64 ctx_addr = cec_init_ctx(hd->work_ptr, hd->work_cap,
                              prob_ptr, prob_len, hints_ptr, hints_len);
  if (ctx_addr == 0ULL) { return CEC_REJECT; }
  CecCtx *cx = (CecCtx *)ctx_addr;
  cx->vm_ctx = vm_ctx;
  cx->wasm_fuel = hd->wasm_fuel;
  return cec_run_ctx_hybrid(cx, hd_ptr);
}
"

end

#guard cec_art_fns.length == 14
#guard cec_art_fns.all (fun f => f.as.length <= 6)

public section

theorem cec_art_read_pairs_wf : Func.Wf cec_art_read_pairs_body := by cec_wf_reify
theorem cec_art_map_cut_wf : Func.Wf cec_art_map_cut_body := by cec_wf_reify
theorem cec_art_build_cone_wf : Func.Wf cec_art_build_cone_body := by cec_wf_reify
theorem cec_art_map_olit_wf : Func.Wf cec_art_map_olit_body := by cec_wf_reify
theorem cec_art_read_targets_wf : Func.Wf cec_art_read_targets_body := by cec_wf_reify
theorem cec_art_commit_wf : Func.Wf cec_art_commit_body := by cec_wf_reify
theorem cec_check_equiv_art_cut_wf : Func.Wf cec_check_equiv_art_cut_body := by cec_wf_reify
theorem cec_art_read_aux_wf : Func.Wf cec_art_read_aux_body := by cec_wf_reify
theorem cec_art_read_aux_olits_wf : Func.Wf cec_art_read_aux_olits_body := by cec_wf_reify
theorem cec_check_equiv_art_cut_aux_wf :
    Func.Wf cec_check_equiv_art_cut_aux_body := by cec_wf_reify
theorem cec_re_strash_wf : Func.Wf cec_re_strash_body := by cec_wf_reify
theorem cec_exec_hint_op_hybrid_wf : Func.Wf cec_exec_hint_op_hybrid_body := by cec_wf_reify
theorem cec_run_ctx_hybrid_wf : Func.Wf cec_run_ctx_hybrid_body := by cec_wf_reify
theorem cec_check_bytes_hybrid_wf : Func.Wf cec_check_bytes_hybrid_body := by cec_wf_reify

theorem cec_art_fns_wf : ∀ f ∈ cec_art_fns, Fn.Wf f := by
  intro f hf
  simp only [cec_art_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cec_art_read_pairs_wf
  · exact cec_art_map_cut_wf
  · exact cec_art_build_cone_wf
  · exact cec_art_map_olit_wf
  · exact cec_art_read_targets_wf
  · exact cec_art_commit_wf
  · exact cec_check_equiv_art_cut_wf
  · exact cec_art_read_aux_wf
  · exact cec_art_read_aux_olits_wf
  · exact cec_check_equiv_art_cut_aux_wf
  · exact cec_re_strash_wf
  · exact cec_exec_hint_op_hybrid_wf
  · exact cec_run_ctx_hybrid_wf
  · exact cec_check_bytes_hybrid_wf

end

end LeanQbe.T.Examples.Cec.Src.ArtBridge
