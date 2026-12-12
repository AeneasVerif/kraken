/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Header
meta import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.DriverRouter`: Unified Theory Router & Self-Certifying `"SUND"` Gate

Part 2 of `Sundance.Src.Driver`: defines `drv_router_gate` (`sundance_solve_and_check`,
`sundance_solve_smt2_bytes`, `sundance_certify_scpr_bytes`) with fail-closed `UNSAT`
verification (`cpc_check_sundance_core_bytes`) and `SAT` model validation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Driver

open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 6. Unified Theory Router & Fail-Closed Self-Certifying `"SUND"` Gate (`drv_router_gate`) -/

cpp0_header! "sundance_driver.hpp" "
#ifndef SUNDANCE_DRIVER_HPP
#define SUNDANCE_DRIVER_HPP

#include \"sundance_types.hpp\"
#include \"sundance_model_eval.hpp\"

extern \"C\" {
u64 sundance_frontend_query_bytes(const u8 *in_ptr, u64 in_len_and_query,
                                  u8 *out_ptr, u64 out_cap, u8 *heap_ptr, u64 heap_cap);
u64 sundance_prop_close_frontend(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                 u8 *out_ptr, u64 out_cap, u8 *work_ptr, u64 work_cap);
u64 sundance_bv_can_route_prob(const u8 *prob_ptr, u64 prob_len, u8 *work_ptr, u64 work_cap);
u64 sundance_bv_solve_prob_fueled(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                  u8 *out_ptr, u64 out_cap, u8 *work_ptr, u64 work_cap);
u64 sundance_cdclt_solve_fe_bytes(const u8 *fe_ptr, u64 fe_len_and_it,
                                  u8 *out_ptr, u64 out_cap, u8 *work_ptr, u64 work_cap);
u64 sundance_lira_solve_cpcp(u64 in_ptr, u64 in_len_and_query,
                             u64 out_ptr, u64 out_cap, u64 heap_ptr, u64 heap_cap);
u64 sundance_nop_solve_fe_bytes(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                u8 *out_ptr, u64 out_cap, u8 *work_ptr, u64 work_cap);
u64 cpc_check_sundance_core_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                                  u64 work_ptr, u64 work_len);
}

#endif
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_router_gate "
#include \"sundance_driver.hpp\"

namespace sundance::drv {

extern \"C\" u64 sundance_validate_model_bytes(const u8 *prob_ptr, u64 prob_len,
                                               const u8 *mdl_ptr, u64 mdl_len,
                                               u8 *work_ptr, u64 work_cap);
extern \"C\" u64 sundance_bv_elim_can_route(const u8 *p, u64 plen, u8 *w, u64 wcap);
extern \"C\" u64 sundance_bv_elim_solve_scpr(const u8 *p, u64 pf, u8 *s, u64 sc, u8 *w, u64 wc);
extern \"C\" u64 sundance_validate_abv_model(const u8 *p, u64 pl, const u8 *m, u64 ml,
                                             u8 *w, u64 wc);

static bool drv_prob_has_arith_preds_or_div(const u8 *p, u64 plen) {
  if (p == nullptr || plen < 64ULL) { return false; }
  u32 ns = drv_rd32(p, 8ULL); u32 nsy = drv_rd32(p, 12ULL); u32 nn = drv_rd32(p, 16ULL);
  u64 node_off = align8_u64(align8_u64(64ULL + static_cast<u64>(ns) * 16ULL) +
                            static_cast<u64>(nsy) * 16ULL);
  if (node_off + static_cast<u64>(nn) * 16ULL > plen) { return false; }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    u32 op = drv_rd32(p, node_off + static_cast<u64>(i) * 16ULL + 8ULL) & 0xFFFFu;
    if (op >= 0x0020u && op <= 0x003Eu) { return true; }
  }
  return false;
}

static u64 drv_cert_exact_bytes(const u8 *c, u64 max_cap) {
  if (max_cap < 64ULL || drv_rd32(c, 0ULL) != CPC_CERT_MAGIC ||
      drv_rd32(c, 4ULL) != CPC_WIRE_VERSION) { return 0ULL; }
  u64 nsx = static_cast<u64>(drv_rd32(c, 8ULL)); u64 nsyx = static_cast<u64>(drv_rd32(c, 12ULL));
  u64 nnx = static_cast<u64>(drv_rd32(c, 16ULL)); u64 npx = static_cast<u64>(drv_rd32(c, 20ULL));
  u64 nlx = static_cast<u64>(drv_rd32(c, 24ULL)); u64 sw = static_cast<u64>(drv_rd32(c, 32ULL));
  u64 ab  = static_cast<u64>(drv_rd32(c, 44ULL));
  u64 step_off = 64ULL + nsx * 16ULL + nsyx * 16ULL + nnx * 16ULL +
                 align8_u64(npx * 4ULL) + nlx * 8ULL;
  u64 tot = align8_u64(align8_u64(step_off + sw * 4ULL) + ab);
  return (tot <= max_cap && tot <= 0xFFFFFFFFULL) ? tot : 0ULL;
}

static u64 drv_solve_bv_prob_to_scpr(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                     u8 *scpr_out, u64 scpr_cap,
                                     u8 *work_ptr, u64 work_cap) {
  u64 plen = prob_len_and_fuel & 0xFFFFFFFFULL;
  u64 pay_off = align8_u64(32ULL + plen);
  if (plen == 0ULL || pay_off >= scpr_cap) { return 0ULL; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { scpr_out[i] = 0u; }
  for (u64 i = 0ULL; i < plen; i = i + 1ULL) { scpr_out[32ULL + i] = prob_ptr[i]; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { scpr_out[z] = 0u; }
  u8 *pay = scpr_out + pay_off; u64 pay_cap = scpr_cap - pay_off;
  u64 rc = sundance_bv_solve_prob_fueled(scpr_out + 32ULL, prob_len_and_fuel,
                                         pay, pay_cap, work_ptr, work_cap);
  if (rc != 10ULL && rc != 20ULL) { return 0ULL; }
  u64 pay_len = (rc == 10ULL) ? static_cast<u64>(drv_rd32(pay, 12ULL))
                              : drv_cert_exact_bytes(pay, pay_cap);
  if (pay_len == 0ULL || pay_len > pay_cap) { return 0ULL; }
  u32 n_steps = (rc == 20ULL) ? drv_rd32(pay, 28ULL) : 0u;
  drv_wr32(scpr_out, 0ULL, SCPR_MAGIC_U32); drv_wr32(scpr_out, 4ULL, static_cast<u32>(rc));
  drv_wr32(scpr_out, 8ULL, 32u);            drv_wr32(scpr_out, 12ULL, static_cast<u32>(plen));
  drv_wr32(scpr_out, 16ULL, static_cast<u32>(pay_off));
  drv_wr32(scpr_out, 20ULL, static_cast<u32>(pay_len));
  drv_wr32(scpr_out, 24ULL, n_steps);       drv_wr32(scpr_out, 28ULL, (rc == 20ULL) ? 2u : 0u);
  return rc;
}

static void drv_reset_sund_hdr(u8 *out_ptr, u32 eng, u32 flags, u32 tmask, u32 lid) {
  for (u64 i = 0ULL; i < 64ULL; i = i + 1ULL) { out_ptr[i] = 0u; }
  drv_wr32(out_ptr, 0ULL, SUND_MAGIC_U32); drv_wr32(out_ptr, 4ULL, SUND_VERSION);
  drv_wr32(out_ptr, 8ULL, SUND_UNKNOWN);   drv_wr32(out_ptr, 12ULL, eng);
  drv_wr32(out_ptr, 16ULL, flags);         drv_wr32(out_ptr, 20ULL, tmask);
  drv_wr32(out_ptr, 24ULL, lid);
}

static void drv_copy_prob_to_sund(u8 *out_ptr, u64 out_cap, const u8 *prob_ptr, u64 plen) {
  if (plen > 0ULL && plen <= 0xFFFFFFFFULL && 64ULL + plen <= out_cap) {
    for (u64 i = 0ULL; i < plen; i = i + 1ULL) { out_ptr[64ULL + i] = prob_ptr[i]; }
    drv_wr32(out_ptr, 36ULL, 64u); drv_wr32(out_ptr, 40ULL, static_cast<u32>(plen));
  }
}

static bool drv_bytes_eq(const u8 *a, const u8 *b, u64 n) {
  for (u64 i = 0ULL; i < n; i = i + 1ULL) { if (a[i] != b[i]) { return false; } }
  return true;
}

static bool drv_prob_hdr_ok(const u8 *p, u64 plen) {
  if (p == nullptr || plen < 64ULL || drv_rd32(p, 0ULL) != CPC_PROB_MAGIC ||
      drv_rd32(p, 4ULL) != CPC_WIRE_VERSION || drv_rd32(p, 48ULL) != 0u ||
      drv_rd32(p, 52ULL) != 0u || drv_rd32(p, 56ULL) != 0u || drv_rd32(p, 60ULL) != 0u) {
    return false;
  }
  u64 off = 64ULL;
  for (u32 k = 0u; k < 8u; k = k + 1u) {
    u32 ck = drv_rd32(p, 8ULL + static_cast<u64>(k) * 4ULL);
    if (ck > ((k == 3u || k == 4u) ? 0x400000u : 0x100000u)) { return false; }
    u64 esz = (k < 3u) ? 16ULL : ((k == 4u) ? 8ULL : 4ULL);
    off = align8_u64(off + static_cast<u64>(ck) * esz);
  }
  return off <= plen && static_cast<u64>(drv_rd32(p, 40ULL)) == off;
}

static bool drv_prob_matches_orig(const u8 *orig, u64 orig_len, const u8 *ext, u64 ext_len) {
  if (!drv_prob_hdr_ok(orig, orig_len) || !drv_prob_hdr_ok(ext, ext_len) ||
      drv_rd32(orig, 44ULL) != drv_rd32(ext, 44ULL)) { return false; }
  u64 oo = 64ULL; u64 eo = 64ULL;
  u64 o_syo = 0ULL; u64 o_no = 0ULL; u64 o_ao = 0ULL; u64 e_syo = 0ULL;
  for (u32 k = 0u; k < 8u; k = k + 1u) {
    u32 oc = drv_rd32(orig, 8ULL + static_cast<u64>(k) * 4ULL);
    u32 ec = drv_rd32(ext,  8ULL + static_cast<u64>(k) * 4ULL);
    if ((k < 5u) ? (ec < oc) : (ec != oc)) { return false; }
    u64 esz = (k < 3u) ? 16ULL : ((k == 4u) ? 8ULL : 4ULL);
    if (!drv_bytes_eq(orig + oo, ext + eo, static_cast<u64>(oc) * esz)) { return false; }
    if (k == 1u) { o_syo = oo; e_syo = eo; }
    if (k == 2u) { o_no = oo; }
    if (k == 5u) { o_ao = oo; }
    oo = align8_u64(oo + static_cast<u64>(oc) * esz);
    eo = align8_u64(eo + static_cast<u64>(ec) * esz);
  }
  u32 o_ns = drv_rd32(orig, 8ULL);  u32 e_ns = drv_rd32(ext, 8ULL);
  u32 o_nsy = drv_rd32(orig, 12ULL); u32 e_nsy = drv_rd32(ext, 12ULL);
  u32 o_nn = drv_rd32(orig, 16ULL); u32 o_np = drv_rd32(orig, 20ULL);
  u32 o_nl = drv_rd32(orig, 24ULL); u32 o_na = drv_rd32(orig, 28ULL);
  for (u32 s = o_ns; s < e_ns; s = s + 1u) {
    if (drv_rd32(ext, 64ULL + static_cast<u64>(s) * 16ULL + 4ULL) == 9u) { return false; }
  }
  for (u32 y = 0u; y < o_nsy; y = y + 1u) {
    u32 ar = drv_rd32(orig, o_syo + static_cast<u64>(y) * 16ULL + 4ULL) >> 8u;
    u32 po = drv_rd32(orig, o_syo + static_cast<u64>(y) * 16ULL + 12ULL);
    if (static_cast<u64>(po) + static_cast<u64>(ar) > static_cast<u64>(o_np)) { return false; }
  }
  for (u32 y = o_nsy; y < e_nsy; y = y + 1u) {
    u32 sk = drv_rd32(ext, e_syo + static_cast<u64>(y) * 16ULL + 4ULL) & 0xFFu;
    if (sk != 0u && sk != 1u) { return false; }
  }
  for (u32 i = 0u; i < o_nn; i = i + 1u) {
    u64 no = o_no + static_cast<u64>(i) * 16ULL;
    u32 a0 = drv_rd32(orig, no); u32 a1 = drv_rd32(orig, no + 4ULL);
    u32 ar = drv_rd32(orig, no + 8ULL) >> 16u;
    if ((ar == 3u || ar == 6u) &&
        static_cast<u64>(a0) + static_cast<u64>(a1) > static_cast<u64>(o_np)) { return false; }
    if (ar == 4u &&
        static_cast<u64>(a0) + static_cast<u64>(a1) > static_cast<u64>(o_nl)) { return false; }
  }
  for (u32 a = 0u; a < o_na; a = a + 1u) {
    if (drv_rd32(orig, o_ao + static_cast<u64>(a) * 4ULL) >= o_nn) { return false; }
  }
  return true;
}

static u64 drv_gate_scpr_core(const u8 *scpr, u64 scpr_len, u64 meta_packed,
                              u8 *out_ptr, u64 out_cap, u64 *work_pair2) {
  u32 eng = static_cast<u32>(meta_packed & 0xFFULL);
  u32 tmask = static_cast<u32>((meta_packed >> 8) & 0xFFFFFFULL);
  u32 lid = static_cast<u32>(meta_packed >> 32);
  u8 *wptr = reinterpret_cast<u8 *>(work_pair2[0]); u64 wcap = work_pair2[1];
  const u8 *orig_prob = reinterpret_cast<const u8 *>(work_pair2[2]);
  u64 orig_plen = work_pair2[3];
  drv_reset_sund_hdr(out_ptr, eng, 0u, tmask, lid);
  if (orig_prob != nullptr && orig_plen > 0ULL) {
    drv_copy_prob_to_sund(out_ptr, out_cap, orig_prob, orig_plen);
  }
  if (scpr == nullptr || scpr_len < 32ULL || drv_rd32(scpr, 0ULL) != SCPR_MAGIC_U32) {
    return 0ULL;
  }
  u32 verdict = drv_rd32(scpr, 4ULL);
  u64 p_off = static_cast<u64>(drv_rd32(scpr, 8ULL));
  u64 p_len = static_cast<u64>(drv_rd32(scpr, 12ULL));
  u64 pay_off = static_cast<u64>(drv_rd32(scpr, 16ULL));
  u64 pay_len = static_cast<u64>(drv_rd32(scpr, 20ULL));
  u32 n_steps = drv_rd32(scpr, 24ULL);
  if (p_off != 32ULL || p_len == 0ULL || pay_len == 0ULL ||
      p_off + p_len > pay_off || pay_off + pay_len > scpr_len) { return 0ULL; }
  const u8 *prob = scpr + p_off; const u8 *pay = scpr + pay_off;
  if ((orig_prob != nullptr || orig_plen != 0ULL) &&
      !drv_prob_matches_orig(orig_prob, orig_plen, prob, p_len)) {
    drv_wr32(out_ptr, 16ULL,
             (verdict == SUND_SAT) ? SUND_FLAG_MODEL_FAILCLOSE : SUND_FLAG_CERT_FAILCLOSE);
    return 0ULL;
  }
  drv_copy_prob_to_sund(out_ptr, out_cap, prob, p_len);
  u64 out_pay_off = align8_u64(64ULL + p_len);
  if (verdict == SUND_UNSAT) {
    u64 chk = cpc_check_sundance_core_bytes(reinterpret_cast<u64>(prob), p_len,
                                            reinterpret_cast<u64>(pay), pay_len,
                                            reinterpret_cast<u64>(wptr), wcap);
    if (chk != 1ULL) { drv_wr32(out_ptr, 16ULL, SUND_FLAG_CERT_FAILCLOSE); return 0ULL; }
    if (out_pay_off + pay_len > out_cap || out_pay_off + pay_len > 0xFFFFFFFFULL) { return 0ULL; }
    for (u64 z = 64ULL + p_len; z < out_pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
    for (u64 i = 0ULL; i < pay_len; i = i + 1ULL) { out_ptr[out_pay_off + i] = pay[i]; }
    drv_wr32(out_ptr, 8ULL, SUND_UNSAT); drv_wr32(out_ptr, 16ULL, SUND_FLAG_CERT_CHECKED);
    drv_wr32(out_ptr, 28ULL, 1u); drv_wr32(out_ptr, 44ULL, static_cast<u32>(out_pay_off));
    drv_wr32(out_ptr, 48ULL, static_cast<u32>(pay_len)); drv_wr32(out_ptr, 60ULL, n_steps);
    return 20ULL;
  }
  if (verdict == SUND_SAT) {
    u64 mok = (pay_len >= 4ULL && drv_rd32(pay, 0ULL) == 0x4D564241u)
                ? sundance_validate_abv_model(prob, p_len, pay, pay_len, wptr, wcap)
                : sundance_validate_model_bytes(prob, p_len, pay, pay_len, wptr, wcap);
    if (mok != 1ULL) { drv_wr32(out_ptr, 16ULL, SUND_FLAG_MODEL_FAILCLOSE); return 0ULL; }
    if (out_pay_off + pay_len > out_cap || out_pay_off + pay_len > 0xFFFFFFFFULL) { return 0ULL; }
    for (u64 z = 64ULL + p_len; z < out_pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
    for (u64 i = 0ULL; i < pay_len; i = i + 1ULL) { out_ptr[out_pay_off + i] = pay[i]; }
    drv_wr32(out_ptr, 8ULL, SUND_SAT); drv_wr32(out_ptr, 16ULL, SUND_FLAG_MODEL_CHECKED);
    drv_wr32(out_ptr, 32ULL, 1u); drv_wr32(out_ptr, 52ULL, static_cast<u32>(out_pay_off));
    drv_wr32(out_ptr, 56ULL, static_cast<u32>(pay_len));
    return 10ULL;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_certify_scpr_bytes(const u8 *scpr_ptr, u64 scpr_len,
                                             u8 *out_ptr, u64 out_cap,
                                             u8 *work_ptr, u64 work_cap) {
  if (out_ptr == nullptr || out_cap < 64ULL || work_ptr == nullptr || work_cap < 32768ULL) {
    return 0ULL;
  }
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & ~7ULL;
  u64 *wp2 = reinterpret_cast<u64 *>(waddr);
  wp2[0] = waddr + 32ULL; wp2[1] = work_cap - (waddr - reinterpret_cast<u64>(work_ptr)) - 32ULL;
  wp2[2] = 0ULL; wp2[3] = 0ULL;
  return drv_gate_scpr_core(scpr_ptr, scpr_len, 0ULL, out_ptr, out_cap, wp2);
}

extern \"C\" u64 sundance_certify_scpr_for_prob(const u8 *in_ptr, u64 in_len,
                                                u8 *out_ptr, u64 out_cap,
                                                u8 *work_ptr, u64 work_cap) {
  if (out_ptr == nullptr || out_cap < 64ULL || work_ptr == nullptr || work_cap < 32768ULL) {
    return 0ULL;
  }
  drv_reset_sund_hdr(out_ptr, ENG_NONE, 0u, 0u, 0u);
  if (in_ptr == nullptr || in_len < 16ULL || drv_rd32(in_ptr, 0ULL) != 0x50435347u) {
    return 0ULL;
  }
  u64 orig_plen = static_cast<u64>(drv_rd32(in_ptr, 4ULL));
  u64 scpr_off = static_cast<u64>(drv_rd32(in_ptr, 8ULL));
  u64 scpr_len = static_cast<u64>(drv_rd32(in_ptr, 12ULL));
  if (orig_plen < 64ULL || 16ULL + orig_plen > scpr_off || scpr_off + scpr_len > in_len) {
    return 0ULL;
  }
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & ~7ULL;
  u64 *wp2 = reinterpret_cast<u64 *>(waddr);
  wp2[0] = waddr + 32ULL; wp2[1] = work_cap - (waddr - reinterpret_cast<u64>(work_ptr)) - 32ULL;
  wp2[2] = reinterpret_cast<u64>(in_ptr + 16ULL); wp2[3] = orig_plen;
  return drv_gate_scpr_core(in_ptr + scpr_off, scpr_len, 0ULL, out_ptr, out_cap, wp2);
}

extern \"C\" u64 sundance_solve_and_check(const u8 *in_ptr, u64 in_len_and_query,
                                          u8 *out_ptr, u64 out_cap_and_fuel,
                                          u8 *work_ptr, u64 work_cap) {
  u64 out_cap = out_cap_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(out_cap_and_fuel >> 32);
  if (out_ptr == nullptr || out_cap < 128ULL) { return 0ULL; }
  drv_reset_sund_hdr(out_ptr, ENG_NONE, 0u, 0u, 0u);
  if (in_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 in_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 q_enc = static_cast<u32>(in_len_and_query >> 32);
  if (in_len > 0x7FFFFFFFULL) {
    drv_wr32(out_ptr, 16ULL, SUND_FLAG_UNSUP_FAILCLOSE); return 0ULL;
  }
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & ~7ULL;
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 524288ULL) { return 0ULL; }
  u8 *wbase = reinterpret_cast<u8 *>(waddr); u64 *wp2 = reinterpret_cast<u64 *>(wbase);
  u8 *pool_base = wbase + 32ULL; u64 avail = work_cap - pad - 32ULL;
  u64 fe_cap = align8_u64(avail >> 3); u64 want_scpr = align8_u64(out_cap + 64ULL);
  u64 qtr_avail = align8_u64(avail >> 2);
  u64 scpr_cap = (want_scpr < qtr_avail) ? ((want_scpr < 65536ULL) ? 65536ULL : want_scpr)
                                         : qtr_avail;
  if (fe_cap < 32768ULL || avail <= fe_cap + scpr_cap + 327680ULL) { return 0ULL; }
  u8 *fe_buf = pool_base; u8 *scpr_buf = pool_base + fe_cap;
  u8 *eng_work = scpr_buf + scpr_cap; u64 eng_wcap = avail - fe_cap - scpr_cap;
  u32 q_arg = (q_enc == 0u) ? CPC_NONE_ID : (q_enc - 1u);
  if (sundance_frontend_query_bytes(in_ptr, in_len | (static_cast<u64>(q_arg) << 32), fe_buf,
                                    fe_cap, eng_work, eng_wcap) != 1ULL ||
      drv_rd32(fe_buf, 0ULL) != 1u) {
    drv_wr32(out_ptr, 16ULL, SUND_FLAG_UNSUP_FAILCLOSE); return 0ULL;
  }
  u32 tmask = drv_rd32(fe_buf, 40ULL);
  u64 fe_poff = static_cast<u64>(drv_rd32(fe_buf, 48ULL));
  u64 fe_plen = static_cast<u64>(drv_rd32(fe_buf, 52ULL));
  u32 lid = drv_rd32(fe_buf, 80ULL); u32 unsup = drv_rd32(fe_buf, 84ULL);
  u32 n_cs = drv_rd32(fe_buf, 96ULL);
  drv_reset_sund_hdr(out_ptr, ENG_NONE, 0u, tmask, lid);
  if (fe_plen == 0ULL || fe_poff + fe_plen > fe_cap) { return 0ULL; }
  drv_copy_prob_to_sund(out_ptr, out_cap, fe_buf + fe_poff, fe_plen);
  if ((unsup & ~UNSUP_ARRAY) != 0u || (q_enc == 0u && n_cs > 1u)) {
    drv_wr32(out_ptr, 16ULL, SUND_FLAG_UNSUP_FAILCLOSE); return 0ULL;
  }
  u32 eng = ENG_NONE; u64 rc = 0ULL; u64 fuel_hi = static_cast<u64>(fuel32) << 32;
  if (tmask == 0u) {
    eng = ENG_PROP;
    u64 pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | fuel_hi;
    rc = sundance_prop_close_frontend(fe_buf, pk_fe, scpr_buf, scpr_cap, eng_work, eng_wcap);
  } else if ((tmask & THEORY_BV) != 0u) {
    const u8 *fp = fe_buf + fe_poff;
    if ((tmask & ~(THEORY_BV | THEORY_LIA)) == 0u &&
        sundance_bv_can_route_prob(fp, fe_plen, eng_work, eng_wcap) != 0ULL) {
      eng = ENG_BV;
      rc = drv_solve_bv_prob_to_scpr(fp, fe_plen | fuel_hi, scpr_buf, scpr_cap, eng_work, eng_wcap);
    } else if ((tmask & ~(THEORY_BV | THEORY_LIA | THEORY_ARRAY | THEORY_UF)) == 0u &&
               sundance_bv_elim_can_route(fp, fe_plen, eng_work, eng_wcap) != 0ULL) {
      eng = ENG_BV;
      rc = sundance_bv_elim_solve_scpr(fp, fe_plen | fuel_hi, scpr_buf, scpr_cap,
                                       eng_work, eng_wcap);
    } else { drv_wr32(out_ptr, 16ULL, SUND_FLAG_UNSUP_FAILCLOSE); return 0ULL; }
  } else if ((tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) == 0u ||
             ((tmask & (THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) != 0u &&
              (tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY | THEORY_LIA)) == 0u &&
              !drv_prob_has_arith_preds_or_div(fe_buf + fe_poff, fe_plen))) {
    eng = ENG_CDCLT;
    u64 pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | fuel_hi;
    rc = sundance_cdclt_solve_fe_bytes(fe_buf, pk_fe, scpr_buf, scpr_cap, eng_work, eng_wcap);
    if ((tmask & THEORY_LIA) != 0u &&
        (rc == 0ULL || (rc == 10ULL && drv_rd32(scpr_buf, 0ULL) == SCPR_MAGIC_U32 &&
          32ULL + static_cast<u64>(drv_rd32(scpr_buf, 12ULL)) <= scpr_cap &&
          static_cast<u64>(drv_rd32(scpr_buf, 16ULL)) +
            static_cast<u64>(drv_rd32(scpr_buf, 20ULL)) <= scpr_cap &&
          sundance_validate_model_bytes(scpr_buf + 32ULL, drv_rd32(scpr_buf, 12ULL),
            scpr_buf + drv_rd32(scpr_buf, 16ULL), drv_rd32(scpr_buf, 20ULL),
            eng_work, eng_wcap) != 1ULL))) {
      eng = ENG_NOP;
      rc = sundance_nop_solve_fe_bytes(fe_buf, pk_fe, scpr_buf, scpr_cap, eng_work, eng_wcap);
    }
  } else if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF)) == 0u) {
    eng = ENG_LIRA;
    rc = sundance_lira_solve_cpcp(reinterpret_cast<u64>(fe_buf + fe_poff), fe_plen,
                                  reinterpret_cast<u64>(scpr_buf), scpr_cap,
                                  reinterpret_cast<u64>(eng_work), eng_wcap);
  } else if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF | THEORY_ARRAY |
                        THEORY_QUANT | THEORY_DT)) == 0u) {
    eng = ENG_NOP;
    u64 pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | fuel_hi;
    rc = sundance_nop_solve_fe_bytes(fe_buf, pk_fe, scpr_buf, scpr_cap, eng_work, eng_wcap);
  } else { drv_wr32(out_ptr, 16ULL, SUND_FLAG_UNSUP_FAILCLOSE); return 0ULL; }
  drv_wr32(out_ptr, 12ULL, eng);
  if (rc != 10ULL && rc != 20ULL) { return 0ULL; }
  u64 scpr_tot = static_cast<u64>(drv_rd32(scpr_buf, 16ULL)) +
                 static_cast<u64>(drv_rd32(scpr_buf, 20ULL));
  if (scpr_tot > scpr_cap) { return 0ULL; }
  wp2[0] = reinterpret_cast<u64>(eng_work); wp2[1] = eng_wcap;
  wp2[2] = reinterpret_cast<u64>(fe_buf + fe_poff); wp2[3] = fe_plen;
  u64 meta = static_cast<u64>(eng) | (static_cast<u64>(tmask & 0xFFFFFFu) << 8) |
             (static_cast<u64>(lid) << 32);
  return drv_gate_scpr_core(scpr_buf, scpr_tot, meta, out_ptr, out_cap, wp2);
}

extern \"C\" u64 sundance_solve_smt2_bytes(const u8 *in_ptr, u64 in_len,
                                           u8 *out_ptr, u64 out_cap,
                                           u8 *work_ptr, u64 work_cap) {
  if (out_ptr == nullptr || out_cap < 128ULL) { return 0ULL; }
  if (in_len > 0x7FFFFFFFULL) {
    drv_reset_sund_hdr(out_ptr, ENG_NONE, SUND_FLAG_UNSUP_FAILCLOSE, 0u, 0u); return 0ULL;
  }
  u64 capped_out = (out_cap > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : out_cap;
  return sundance_solve_and_check(in_ptr, in_len, out_ptr, capped_out, work_ptr, work_cap);
}

} // namespace sundance::drv
"

end -- @[expose] public section

end LeanQbe.T.Examples.Sundance.Src.Driver
