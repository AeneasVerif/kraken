/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.NopCombineBase
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.NopCombineBase
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.NopCombine`: Certified Nelson-Oppen `LIRA + ARRAY + UF + DT + QUANT` (`SUN-W2-4`)

Part 2 of `NopCombine`: algebraic datatypes (`nop_dt`), E-matching & quantifier instantiation
(`nop_quant`), equality/distinct/UF/array theory propagation (`nop_theories`), main CDCL(T) loop
(`nop_solver`), and `SCPR` (`CPCP` + `UFMD`/`DTMD`) entrypoints (`nop_entry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.NopCombine

open LeanQbe.T LeanQbe.T.Frontend.C0.Cpp LeanQbe.T.Std.Alloc.Src LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.Header LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true) nop_dt "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static u32 nop_find_dt_sort(NopWs const *ws, u32 sort_id) {
  for (u32 i = 0u; i < ws->n_dt_sorts; i = i + 1u) {
    if (ws->dt_sorts[i].sort_id == sort_id) { return i; } }
  return NOP_NONE; }
bool nop_load_dt_table(NopWs *ws) {
  TermArena const *ar = ws->arena;
  if (ar->n_dt == 0u) { return true; }
  u32 pos = 0u;
  while (pos < ar->n_dt) {
    if (pos + 2u > ar->n_dt) { return false; }
    u32 dsid = ar->dt_words[pos]; u32 nc = ar->dt_words[pos + 1u]; pos = pos + 2u;
    if (dsid >= ar->n_sorts || nc == 0u) { return false; }
    if (ws->n_dt_sorts >= ws->cap_dt_sorts) {
      u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_sorts),
                             &ws->cap_dt_sorts, ws->n_dt_sorts + 1u, sizeof(NopDtSort));
      if (p == 0ULL) { return false; }
      ws->dt_sorts = reinterpret_cast<NopDtSort *>(p); }
    u32 di = ws->n_dt_sorts;
    if (di >= 64u) { return false; }
    ws->dt_sorts[di].sort_id = dsid;
    ws->dt_sorts[di].first_ctor = ws->n_dt_ctors; ws->dt_sorts[di].n_ctors = nc;
    ws->dt_sorts[di].is_rec = 0u; ws->n_dt_sorts = di + 1u;
    for (u32 c = 0u; c < nc; c = c + 1u) {
      if (pos + 2u > ar->n_dt) { return false; }
      u32 csym = ar->dt_words[pos]; u32 ns = ar->dt_words[pos + 1u]; pos = pos + 2u;
      if (csym >= ws->n_sym_map || pos + ns > ar->n_dt) { return false; }
      if (ws->n_dt_ctors >= ws->cap_dt_ctors) {
        u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_ctors),
                               &ws->cap_dt_ctors, ws->n_dt_ctors + 1u, sizeof(NopDtCtor));
        if (p == 0ULL) { return false; }
        ws->dt_ctors = reinterpret_cast<NopDtCtor *>(p); }
      u32 soff = ws->n_dt_sels;
      if (soff + ns > ws->cap_dt_sels) {
        u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_sel_syms),
                                &ws->cap_dt_sels, soff + ns, 4ULL);
        u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_sel_sorts),
                                &ws->cap_dt_sels2, soff + ns, 4ULL);
        if (p0 == 0ULL || p1 == 0ULL) { return false; }
        ws->dt_sel_syms = reinterpret_cast<u32 *>(p0);
        ws->dt_sel_sorts = reinterpret_cast<u32 *>(p1); }
      u32 ci = ws->n_dt_ctors; ws->dt_ctors[ci].csym = csym; ws->dt_ctors[ci].dt_idx = di;
      ws->dt_ctors[ci].arity = ns; ws->dt_ctors[ci].sel_off = soff;
      ws->sym_to_ctor[csym] = ci; ws->n_dt_ctors = ci + 1u;
      for (u32 j = 0u; j < ns; j = j + 1u) {
        u32 ss = ar->dt_words[pos + j];
        if (ss >= ws->n_sym_map) { return false; }
        ws->dt_sel_syms[soff + j] = ss; ws->dt_sel_sorts[soff + j] = ar->syms[ss].ret_sort;
        ws->sym_to_sel_ctor[ss] = ci; ws->sym_to_sel_fidx[ss] = j; }
      ws->n_dt_sels = soff + ns; pos = pos + ns; } }
  for (u32 c = 0u; c < ws->n_dt_ctors; c = c + 1u) {
    u32 di = ws->dt_ctors[c].dt_idx; u32 ns = ws->dt_ctors[c].arity;
    for (u32 j = 0u; j < ns; j = j + 1u) {
      if (nop_find_dt_sort(ws, ws->dt_sel_sorts[ws->dt_ctors[c].sel_off + j]) != NOP_NONE) {
        ws->dt_sorts[di].is_rec = 1u; break; } } }
  return true; }
bool nop_emit_uf_path_eq(NopWs *ws, u32 u_tid, u32 v_tid, i32 eq_uv) {
  TermArena *ar = ws->arena;
  if (u_tid == v_tid || eq_uv <= 0 || nop_uf_root(ws, u_tid) != nop_uf_root(ws, v_tid)) {
    return false; }
  u32 nn = ar->n_nodes;
  if (!nop_ensure_tid_cap(ws, nn + 1u)) { return false; }
  u32 du = 0u; u32 cu = u_tid;
  while (cu < ws->cap_ufp && ws->uf_parent[cu] != cu && du < nn) {
    du = du + 1u; cu = ws->uf_parent[cu]; }
  u32 dv = 0u; u32 cv = v_tid;
  while (cv < ws->cap_ufp && ws->uf_parent[cv] != cv && dv < nn) {
    dv = dv + 1u; cv = ws->uf_parent[cv]; }
  u32 need_w = (du + dv + 8u) * 4u;
  if (!nop_ensure_aux_u32(ws, need_w) || !nop_ensure_conf_scr(ws, du + dv + 4u)) { return false; }
  u32 *pu = ws->aux_u32; u32 *pv = pu + (du + 2u);
  u32 lu = 0u; cu = u_tid;
  while (true) { pu[lu] = cu; lu = lu + 1u; if (ws->uf_parent[cu] == cu || lu > du + 1u) { break; }
    cu = ws->uf_parent[cu]; }
  u32 lv = 0u; cv = v_tid;
  while (true) { pv[lv] = cv; lv = lv + 1u; if (ws->uf_parent[cv] == cv || lv > dv + 1u) { break; }
    cv = ws->uf_parent[cv]; }
  while (lu > 1u && lv > 1u && pu[lu - 2u] == pv[lv - 2u]) { lu = lu - 1u; lv = lv - 1u; }
  u32 n_edges = (lu - 1u) + (lv - 1u);
  if (n_edges == 0u) { return false; }
  if (n_edges == 1u) {
    i32 el = (lu > 1u) ? ws->uf_edge_lit[u_tid] : ws->uf_edge_lit[v_tid];
    if (el == eq_uv) { return false; } }
  u32 key_a = (u_tid < v_tid) ? u_tid : v_tid; u32 key_b = (u_tid < v_tid) ? v_tid : u_tid;
  u64 ph = FX_SEED;
  for (u32 i = 0u; i + 1u < lu; i = i + 1u) {
    ph = fx_mix64(ph, static_cast<u64>(ws->uf_edge_lit[pu[i]])); }
  for (u32 i = lv - 1u; i > 0u; i = i - 1u) {
    ph = fx_mix64(ph, static_cast<u64>(ws->uf_edge_lit[pv[i - 1u]])); }
  if (!nop_dedup_insert(ws, (static_cast<u64>(key_a) << 32) | key_b, ph, DEDUP_EQ_TRANS)) {
    return false; }
  u32 n_cc = n_edges + 1u;
  u32 *nodes = pv + (dv + 2u); u32 *dtids = nodes + n_cc;
  u32 clen = 0u;
  for (u32 i = 0u; i < lu; i = i + 1u) { nodes[i] = pu[i]; }
  for (u32 i = 0u; i + 1u < lv; i = i + 1u) { nodes[lu + i] = pv[lv - 2u - i]; }
  for (u32 i = 0u; i + 1u < lu; i = i + 1u) {
    i32 el = ws->uf_edge_lit[pu[i]];
    if (el <= 0) { return false; }
    ws->conf_scr[clen] = -el;
    dtids[clen] = nop_mk_not_tid(ws, ws->bvars[lit_to_bv(el)].tid);
    if (dtids[clen] == NOP_NONE) { return false; }
    clen = clen + 1u; }
  for (u32 i = lv - 1u; i > 0u; i = i - 1u) {
    i32 el = ws->uf_edge_lit[pv[i - 1u]];
    if (el <= 0) { return false; }
    ws->conf_scr[clen] = -el;
    dtids[clen] = nop_mk_not_tid(ws, ws->bvars[lit_to_bv(el)].tid);
    if (dtids[clen] == NOP_NONE) { return false; }
    clen = clen + 1u; }
  ws->conf_scr[clen] = eq_uv; dtids[clen] = ws->bvars[lit_to_bv(eq_uv)].tid; clen = clen + 1u;
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->conf_scr, clen); }
  u32 concl = (clen == 2u) ? nop_mk_or2_tid(ws, dtids[0], dtids[1]) : NOP_NONE;
  if (clen > 2u) {
    auto r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, clen), ar->sid_bool);
    if (r.is_ok() && nop_ensure_tid_cap(ws, r.value_unchecked() + 1u)) {
      concl = r.value_unchecked(); } }
  if (concl == NOP_NONE) { return false; }
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * n_edges) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (end_off > ws->cap_cert_aux) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, end_off, 1ULL);
    if (p == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(p); }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, n_edges);     write_u32_le(cp + 16ULL, 0u);
  write_u32_le(cp + 20ULL, n_cc - 1u);
  for (u32 i = 0u; i < n_cc; i = i + 1u) {
    write_u32_le(cp + static_cast<u64>(6u + 4u * i + 1u) * 4ULL, nodes[i]);
    write_u32_le(mp + static_cast<u64>(i) * 4ULL, nodes[i]); }
  u32 ep = 6u + 4u * n_cc;
  for (u32 i = 0u; i < n_edges; i = i + 1u) {
    write_u32_le(cp + static_cast<u64>(ep + 2u * i) * 4ULL, i);
    write_u32_le(cp + static_cast<u64>(ep + 2u * i + 1u) * 4ULL, i + 1u); }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, concl, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, ws->conf_scr, clen) &&
         nop_add_clause(ws, ws->conf_scr, clen); }
static bool nop_dt_emit_split(NopWs *ws, u32 x_tid) {
  TermArena *ar = ws->arena; u32 dsid = ar->nodes[x_tid].sort_id;
  u32 di = nop_find_dt_sort(ws, dsid);
  if (di == NOP_NONE || !nop_dedup_insert(ws, x_tid, dsid, DEDUP_DT_SPLIT)) { return false; }
  u32 fc = ws->dt_sorts[di].first_ctor; u32 nc = ws->dt_sorts[di].n_ctors;
  if (nc == 0u || !nop_ensure_aux_u32(ws, nc + 4u) || !nop_ensure_conf_scr(ws, nc + 4u)) {
    return false; }
  for (u32 c = 0u; c < nc; c = c + 1u) {
    u32 cidx = fc + c; u32 csym = ws->dt_ctors[cidx].csym;
    auto tr = arena_mk_dt_tester(*ar, x_tid, csym);
    if (!tr.is_ok()) { ws->err = 1u; return false; }
    u32 ttid = tr.value_unchecked();
    if (!nop_translate_subdag(ws, ttid)) { return false; }
    i32 tl = ws->tid_to_lit[ttid];
    if (tl <= 0) { ws->err = 1u; return false; }
    u32 tbv = lit_to_bv(tl);
    bool is_base = true;
    for (u32 j = 0u; j < ws->dt_ctors[cidx].arity; j = j + 1u) {
      if (nop_find_dt_sort(ws, ws->dt_sel_sorts[ws->dt_ctors[cidx].sel_off + j]) != NOP_NONE) {
        is_base = false; break; } }
    if (ws->saved_phase[tbv] == 0) {
      ws->saved_phase[tbv] = is_base ? static_cast<i8>(1) : static_cast<i8>(-1); }
    ws->aux_u32[c] = ttid; ws->conf_scr[c] = tl; }
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->conf_scr, nc); }
  u32 concl = (nc == 1u) ? ws->aux_u32[0]
            : ((nc == 2u) ? nop_mk_or2_tid(ws, ws->aux_u32[0], ws->aux_u32[1]) : NOP_NONE);
  if (nc > 2u) {
    auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(ws->aux_u32, nc), ar->sid_bool);
    if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
      concl = pr.value_unchecked(); } }
  return concl != NOP_NONE && nop_cpcp_emit_cl(ws, STEP_DT_SPLIT, concl, ws->conf_scr, nc); }
static bool nop_dt_emit_cons_eq(NopWs *ws, u32 test_tid, u32 csym, u32 scrut, u32 tbv) {
  TermArena *ar = ws->arena;
  if (csym >= ws->n_sym_map || ws->sym_to_ctor[csym] == NOP_NONE) { return false; }
  if (!nop_dedup_insert(ws, scrut, csym, DEDUP_DT_CONSEQ)) { return false; }
  u32 ci = ws->sym_to_ctor[csym]; u32 ns = ws->dt_ctors[ci].arity;
  u32 soff = ws->dt_ctors[ci].sel_off; u32 rhs = NOP_NONE;
  if (ns == 0u) {
    auto rr = arena_mk_sym_ref(*ar, csym);
    if (!rr.is_ok()) { ws->err = 1u; return false; }
    rhs = rr.value_unchecked();
  } else {
    if (!nop_ensure_aux_u32(ws, ns + 4u)) { return false; }
    for (u32 j = 0u; j < ns; j = j + 1u) {
      ws->u32_scr[0] = scrut;
      auto sr = arena_mk_sym_app(*ar, ws->dt_sel_syms[soff + j], span<const u32>(ws->u32_scr, 1u));
      if (!sr.is_ok()) { ws->err = 1u; return false; }
      ws->aux_u32[j] = sr.value_unchecked(); }
    auto cr = arena_mk_sym_app(*ar, csym, span<const u32>(ws->aux_u32, ns));
    if (!cr.is_ok()) { ws->err = 1u; return false; }
    rhs = cr.value_unchecked(); }
  if (!nop_translate_subdag(ws, rhs)) { return false; }
  i32 eql = nop_mk_eq_lit(ws, scrut, rhs);
  if (eql <= 0) { ws->err = 1u; return false; }
  ws->unit4[0] = bv_neg_lit(tbv); ws->unit4[1] = eql;
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->unit4, 2u); }
  u32 concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, test_tid), ws->bvars[lit_to_bv(eql)].tid);
  return concl != NOP_NONE && nop_cpcp_emit_cl(ws, STEP_DT_CONSEQ, concl, ws->unit4, 2u); }
static bool nop_dt_occurs_check(NopWs *ws) {
  TermArena *ar = ws->arena; u32 nn = ar->n_nodes;
  if (nn > ws->cap_dt_oc_c) {
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_oc_col),
                            &ws->cap_dt_oc_c, nn + 16u, 4ULL);
    u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_oc_par),
                            &ws->cap_dt_oc_p, nn + 16u, 4ULL);
    if (p0 == 0ULL || p1 == 0ULL) { return false; }
    ws->dt_oc_col = reinterpret_cast<u32 *>(p0); ws->dt_oc_par = reinterpret_cast<u32 *>(p1); }
  for (u32 i = 0u; i < nn; i = i + 1u) { ws->dt_oc_col[i] = 0u; ws->dt_oc_par[i] = NOP_NONE; }
  if (!nop_ensure_aux_u32(ws, nn * 2u + 32u)) { return false; }
  u32 *stk = ws->aux_u32;
  for (u32 i = 0u; i < ws->n_dt_terms; i = i + 1u) {
    u32 r0 = nop_uf_root(ws, ws->dt_terms[i]);
    if (r0 >= nn || ws->dt_oc_col[r0] != 0u || ws->dt_cls_ctor[r0] == NOP_NONE) { continue; }
    u32 sp = 1u; stk[0] = r0 << 1u;
    while (sp > 0u) {
      u32 item = stk[sp - 1u]; u32 r = item >> 1u;
      if ((item & 1u) != 0u) { ws->dt_oc_col[r] = 2u; sp = sp - 1u; continue; }
      if (ws->dt_oc_col[r] == 2u) { sp = sp - 1u; continue; }
      ws->dt_oc_col[r] = 1u; stk[sp - 1u] = (r << 1u) | 1u;
      u32 ct = ws->dt_cls_ctor[r];
      if (ct == NOP_NONE || node_op(ar->nodes[ct]) != NodeOp::SYM_APP) { continue; }
      u32 na = ar->nodes[ct].a1 - 1u; u32 aoff = ar->nodes[ct].a0 + 1u;
      for (u32 k = 0u; k < na; k = k + 1u) {
        u32 ch = ar->pool[aoff + k];
        if (ar->sorts[ar->nodes[ch].sort_id].kind != static_cast<u32>(SortKind::DT)) { continue; }
        u32 cr = nop_uf_root(ws, ch);
        if (cr >= nn) { continue; }
        if (ws->dt_oc_col[cr] == 1u) {
          u32 clen = 0u;
          ws->dt_cyc_p[0] = ct; ws->dt_cyc_c[0] = ch; clen = 1u;
          u32 walk = r;
          while (walk != cr && clen < 14u) {
            u32 pr = ws->dt_oc_par[walk];
            if (pr == NOP_NONE || ws->dt_cls_ctor[pr] == NOP_NONE) { clen = 0u; break; }
            u32 pct = ws->dt_cls_ctor[pr]; u32 pna = ar->nodes[pct].a1 - 1u;
            u32 found_ch = NOP_NONE;
            for (u32 j = 0u; j < pna; j = j + 1u) {
              u32 pch = ar->pool[ar->nodes[pct].a0 + 1u + j];
              if (ar->sorts[ar->nodes[pch].sort_id].kind == static_cast<u32>(SortKind::DT) &&
                  nop_uf_root(ws, pch) == walk) { found_ch = pch; break; } }
            if (found_ch == NOP_NONE) { clen = 0u; break; }
            ws->dt_cyc_p[clen] = pct; ws->dt_cyc_c[clen] = found_ch; clen = clen + 1u; walk = pr; }
          if (clen == 0u || walk != cr) { return false; }
          u32 x_tid = ws->dt_cyc_c[0]; u32 cur = x_tid; ws->u32_scr[0] = x_tid;
          for (u32 step = 0u; step < clen; step = step + 1u) {
            u32 pt = ws->dt_cyc_p[step]; u32 c_exp = ws->dt_cyc_c[step];
            if (cur == c_exp) { cur = pt; } else {
              NodeRec const &pn = ar->nodes[pt]; u32 pna = pn.a1 - 1u;
              if (pna > 16u || !nop_ensure_aux_u32(ws, pna + 4u)) { return false; }
              u32 csym = ar->pool[pn.a0];
              for (u32 j = 0u; j < pna; j = j + 1u) {
                u32 aj = ar->pool[pn.a0 + 1u + j];
                ws->aux_u32[j] = (aj == c_exp) ? cur : aj; }
              auto nr = arena_mk_sym_app(*ar, csym, span<const u32>(ws->aux_u32, pna));
              if (!nr.is_ok()) { ws->err = 1u; return false; }
              cur = nr.value_unchecked(); }
            if (!nop_translate_subdag(ws, cur)) { return false; }
            ws->u32_scr[1u + step] = cur; }
          u32 y_tid = cur;
          i32 eqv = nop_mk_eq_lit(ws, x_tid, y_tid);
          if (eqv <= 0 || !nop_dedup_insert(ws, x_tid, y_tid, DEDUP_DT_CYC)) { return false; }
          u32 neq = nop_mk_not_tid(ws, ws->bvars[lit_to_bv(eqv)].tid);
          ws->unit4[0] = -eqv;
          if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->unit4, 1u); }
          bool ok = neq != NOP_NONE &&
                    nop_cpcp_push_step(ws, STEP_DT_CYCLE, neq, 0u, ws->u32_scr, clen + 1u) &&
                    nop_cpcp_add_base_cl(ws, ws->unit4, 1u) && nop_add_clause(ws, ws->unit4, 1u);
          if (ok && nop_uf_root(ws, x_tid) == nop_uf_root(ws, y_tid)) {
            nop_emit_uf_path_eq(ws, x_tid, y_tid, eqv); }
          return ok; }
        if (ws->dt_oc_col[cr] == 0u && ws->dt_cls_ctor[cr] != NOP_NONE && sp < nn * 2u) {
          ws->dt_oc_par[cr] = r; stk[sp] = cr << 1u; sp = sp + 1u; } } } }
  return false; }
bool nop_check_dt_model(NopWs *ws, bool do_final_splits) {
  if (ws->n_dt_sorts == 0u || ws->err != 0u) { return false; }
  TermArena *ar = ws->arena; u32 nn = ar->n_nodes; u32 added = 0u;
  if (nn > ws->cap_dt_cls_c) {
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_cls_ctor),
                            &ws->cap_dt_cls_c, nn + 16u, 4ULL);
    u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_cls_test),
                            &ws->cap_dt_cls_t, nn + 16u, 4ULL);
    if (p0 == 0ULL || p1 == 0ULL) { return false; }
    ws->dt_cls_ctor = reinterpret_cast<u32 *>(p0); ws->dt_cls_test = reinterpret_cast<u32 *>(p1); }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    ws->dt_cls_ctor[i] = NOP_NONE; ws->dt_cls_test[i] = NOP_NONE; }
  u32 snap_tests = ws->n_dt_tests;
  for (u32 i = 0u; i < snap_tests && added < 32u; i = i + 1u) {
    NopDtTestRec const &tr = ws->dt_tests[i];
    u32 creal = nop_dt_term_ctor(ws, tr.scrut_tid);
    if (creal == NOP_NONE) { continue; }
    u32 cwant = ws->sym_to_ctor[tr.csym];
    if (creal == cwant && ws->assign[tr.bv] <= 0) {
      if (nop_dedup_insert(ws, tr.tid, 1ULL, DEDUP_DT_TEST)) {
        ws->unit4[0] = bv_pos_lit(tr.bv);
        if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 1u); }
        else { nop_cpcp_emit_cl(ws, STEP_DT_TEST, tr.tid, ws->unit4, 1u); }
        added = added + 1u; }
    } else if (creal != cwant && ws->assign[tr.bv] >= 0) {
      if (nop_dedup_insert(ws, tr.tid, 0ULL, DEDUP_DT_TEST)) {
        ws->unit4[0] = bv_neg_lit(tr.bv);
        if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 1u); }
        else { nop_cpcp_emit_cl(ws, STEP_DT_TEST, nop_mk_not_tid(ws, tr.tid), ws->unit4, 1u); }
        added = added + 1u; } } }
  u32 snap_terms = ws->n_dt_terms;
  for (u32 i = 0u; i < snap_terms && added < 32u; i = i + 1u) {
    u32 u = ws->dt_terms[i]; u32 cu = nop_dt_term_ctor(ws, u);
    if (cu == NOP_NONE) { continue; }
    u32 r = nop_uf_root(ws, u);
    if (r >= nn) { continue; }
    u32 v = ws->dt_cls_ctor[r];
    if (v == NOP_NONE) { ws->dt_cls_ctor[r] = u; continue; }
    if (v == u) { continue; }
    u32 cv = nop_dt_term_ctor(ws, v);
    if (cu != cv) {
      i32 eqv = nop_mk_eq_lit(ws, u, v);
      if (eqv > 0) {
        u64 ka = (u < v) ? u : v; u64 kb = (u < v) ? v : u;
        if (nop_dedup_insert(ws, ka, kb, DEDUP_DT_CLASH)) {
          ws->unit4[0] = -eqv;
          if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 1u); }
          else {
            u32 nt = nop_mk_not_tid(ws, ws->bvars[lit_to_bv(eqv)].tid);
            nop_cpcp_emit_cl(ws, STEP_DT_CLASH, nt, ws->unit4, 1u); }
          added = added + 1u; }
        if (nop_emit_uf_path_eq(ws, u, v, eqv)) { added = added + 1u; } }
    } else if (ws->dt_ctors[cu].arity > 0u) {
      u32 na = ws->dt_ctors[cu].arity;
      for (u32 k = 0u; k < na && added < 32u; k = k + 1u) {
        u32 au = ar->pool[ar->nodes[u].a0 + 1u + k]; u32 av = ar->pool[ar->nodes[v].a0 + 1u + k];
        if (ws->val_eid[au] == ws->val_eid[av]) { continue; }
        i32 equv = nop_mk_eq_lit(ws, u, v); i32 eqa = nop_mk_eq_lit(ws, au, av);
        if (equv > 0 && eqa > 0) {
          if (nop_dedup_insert(ws, (static_cast<u64>(u) << 32) | v, k, DEDUP_DT_INJ)) {
            ws->unit4[0] = -equv; ws->unit4[1] = eqa;
            if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 2u); }
            else {
              u32 concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, ws->bvars[lit_to_bv(equv)].tid),
                                         ws->bvars[lit_to_bv(eqa)].tid);
              nop_cpcp_emit_cl(ws, STEP_DT_INJ, concl, ws->unit4, 2u); }
            added = added + 1u; }
          if (ws->assign[lit_to_bv(equv)] <= 0 && nop_emit_uf_path_eq(ws, u, v, equv)) {
            added = added + 1u; } } } } }
  u32 snap_apps = ws->n_apps;
  for (u32 i = 0u; i < snap_apps && added < 32u; i = i + 1u) {
    NopAppRec const &ap = ws->uf_apps[i];
    if (ap.n_args != 1u || ap.sym_id >= ws->n_sym_map) { continue; }
    u32 wc = ws->sym_to_sel_ctor[ap.sym_id];
    if (wc == NOP_NONE) { continue; }
    u32 fidx = ws->sym_to_sel_fidx[ap.sym_id]; u32 arg = ar->pool[ap.arg_off];
    u32 r = nop_uf_root(ws, arg);
    if (r >= nn) { continue; }
    u32 ct = ws->dt_cls_ctor[r];
    if (ct == NOP_NONE || nop_dt_term_ctor(ws, ct) != wc) { continue; }
    u32 fld = ar->pool[ar->nodes[ct].a0 + 1u + fidx];
    if (ws->val_eid[ap.tid] == ws->val_eid[fld]) { continue; }
    u32 sel_c = ap.tid;
    if (arg != ct) {
      ws->u32_scr[0] = ct;
      auto sr = arena_mk_sym_app(*ar, ap.sym_id, span<const u32>(ws->u32_scr, 1u));
      if (!sr.is_ok() || !nop_translate_subdag(ws, sr.value_unchecked())) { return true; }
      sel_c = sr.value_unchecked(); }
    if (nop_dedup_insert(ws, sel_c, fld, DEDUP_DT_SEL)) {
      i32 eqsf = nop_mk_eq_lit(ws, sel_c, fld);
      if (eqsf > 0) {
        ws->unit4[0] = eqsf;
        if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 1u); }
        else { nop_cpcp_emit_cl(ws, STEP_DT_SEL, ws->bvars[lit_to_bv(eqsf)].tid, ws->unit4, 1u); }
        added = added + 1u; } }
    if (arg != ct) {
      i32 eqac = nop_mk_eq_lit(ws, arg, ct);
      if (eqac > 0 && ws->assign[lit_to_bv(eqac)] <= 0 && nop_emit_uf_path_eq(ws, arg, ct, eqac)) {
        added = added + 1u; } } }
  for (u32 i = 0u; i < snap_tests && added < 32u; i = i + 1u) {
    NopDtTestRec const &tr = ws->dt_tests[i];
    if (nop_dt_term_ctor(ws, tr.scrut_tid) != NOP_NONE) { continue; }
    u32 r = nop_uf_root(ws, tr.scrut_tid);
    if (r >= nn) { continue; }
    u32 ct = ws->dt_cls_ctor[r]; u32 cwant = ws->sym_to_ctor[tr.csym];
    if (ws->assign[tr.bv] > 0) {
      if (ws->dt_cls_test[r] == NOP_NONE) { ws->dt_cls_test[r] = i; }
      if (ct == NOP_NONE || nop_dt_term_ctor(ws, ct) != cwant) {
        if (nop_dt_emit_cons_eq(ws, tr.tid, tr.csym, tr.scrut_tid, tr.bv)) { added = added + 1u; } }
    } else if (ws->assign[tr.bv] < 0 && ct != NOP_NONE && nop_dt_term_ctor(ws, ct) == cwant) {
      if (nop_dt_emit_split(ws, tr.scrut_tid)) { added = added + 1u; } } }
  for (u32 i = 0u; i < snap_terms && added < 32u; i = i + 1u) {
    u32 t = ws->dt_terms[i];
    if (t >= ws->orig_nn || nop_dt_term_ctor(ws, t) != NOP_NONE) { continue; }
    u32 r = nop_uf_root(ws, t);
    if (r >= nn || ws->dt_cls_ctor[r] != NOP_NONE) { continue; }
    u32 di = nop_find_dt_sort(ws, ar->nodes[t].sort_id);
    if (di == NOP_NONE) { continue; }
    if (ws->dt_sorts[di].n_ctors == 1u && ws->dt_ctors[ws->dt_sorts[di].first_ctor].arity == 0u) {
      if (nop_dt_emit_split(ws, t)) { added = added + 1u; } } }
  if (added > 0u) { return true; }
  if (nop_dt_occurs_check(ws)) { return true; }
  if (do_final_splits) {
    for (u32 i = 0u; i < snap_terms && added < 16u; i = i + 1u) {
      u32 t = ws->dt_terms[i];
      if (t >= ws->orig_nn || nop_dt_term_ctor(ws, t) != NOP_NONE) { continue; }
      u32 r = nop_uf_root(ws, t);
      if (r >= nn || ws->dt_cls_ctor[r] != NOP_NONE) { continue; }
      if (nop_dt_emit_split(ws, t)) { added = added + 1u; } } }
  return added > 0u; }
u64 nop_emit_dtmd_header(NopWs *ws, u8 *dst, u64 cap) {
  TermArena const *ar = ws->arena; u32 nn = ar->n_nodes;
  if (cap < 32ULL) { return 0ULL; }
  if (nn > ws->cap_dt_cls_c) {
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dt_cls_ctor),
                            &ws->cap_dt_cls_c, nn + 16u, 4ULL);
    if (p0 == 0ULL) { return 0ULL; }
    ws->dt_cls_ctor = reinterpret_cast<u32 *>(p0); }
  for (u32 i = 0u; i < nn; i = i + 1u) { ws->dt_cls_ctor[i] = NOP_NONE; }
  for (u32 i = 0u; i < ws->n_dt_terms; i = i + 1u) {
    u32 t = ws->dt_terms[i]; u32 ct = nop_dt_term_ctor(ws, t);
    if (ct != NOP_NONE) {
      u32 r = nop_uf_root(ws, t);
      if (r < nn && ws->dt_cls_ctor[r] == NOP_NONE) { ws->dt_cls_ctor[r] = t; } } }
  if (!nop_ensure_tid_cap(ws, nn + 1u)) { return 0ULL; }
  for (u32 i = 0u; i < nn; i = i + 1u) { ws->vis_scr[i] = 0u; }
  u64 pos = 24ULL; u32 n_cls = 0u; u32 fresh = 0u;
  for (u32 i = 0u; i < ws->n_dt_terms; i = i + 1u) {
    u32 t = ws->dt_terms[i]; u32 r = nop_uf_root(ws, t);
    if (r >= nn || ws->vis_scr[r] != 0u) { continue; }
    ws->vis_scr[r] = 1u; u32 ct = ws->dt_cls_ctor[r]; u32 dsid = ar->nodes[t].sort_id;
    u32 csym = NOP_NONE; u32 car = 0u; u32 aoff = 0u;
    if (ct != NOP_NONE) {
      u32 ci = nop_dt_term_ctor(ws, ct); csym = ws->dt_ctors[ci].csym;
      car = ws->dt_ctors[ci].arity; aoff = (car > 0u) ? (ar->nodes[ct].a0 + 1u) : 0u;
    } else {
      u32 di = nop_find_dt_sort(ws, dsid);
      if (di == NOP_NONE) { return 0ULL; }
      u32 pick = ws->dt_sorts[di].first_ctor;
      for (u32 c = 0u; c < ws->dt_sorts[di].n_ctors; c = c + 1u) {
        u32 ci = ws->dt_sorts[di].first_ctor + c;
        if (ws->dt_ctors[ci].arity > 0u) { pick = ci; break; } }
      csym = ws->dt_ctors[pick].csym; car = ws->dt_ctors[pick].arity; }
    if (pos + 16ULL + static_cast<u64>(car) * 4ULL > cap) { return 0ULL; }
    write_u32_le(dst + pos + 0ULL, ws->val_eid[r]); write_u32_le(dst + pos + 4ULL, dsid);
    write_u32_le(dst + pos + 8ULL, csym);           write_u32_le(dst + pos + 12ULL, car);
    pos = pos + 16ULL;
    for (u32 j = 0u; j < car; j = j + 1u) {
      u32 ae = (ct != NOP_NONE) ? ws->val_eid[ar->pool[aoff + j]] : (0x50000000u + fresh);
      if (ct == NOP_NONE) { fresh = fresh + 1u; }
      write_u32_le(dst + pos, ae); pos = pos + 4ULL; }
    n_cls = n_cls + 1u; }
  u64 ap = align8_u64(pos);
  if (ap > cap) { return 0ULL; }
  for (u64 z = pos; z < ap; z = z + 1ULL) { dst[z] = 0u; }
  write_u32_le(dst + 16ULL, n_cls); write_u32_le(dst + 20ULL, 0u);
  return ap; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_quant "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_eval_aff_br(NopWs *ws, u32 tid, BigRat *out) {
  NopAffForm const *f = &ws->aff[tid]; br_copy(out, &f->c);
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    NopAffTerm const *t = &ws->aff_terms[f->off + i];
    if (sundance_lira_get_model_bignum(ws->ctx_h, t->var, ws->tmp_nd2) == 0u) {
      ws->err = 1u; return false; }
    ws->br1.num = ws->tmp_nd2[0]; ws->br1.den = ws->tmp_nd2[1];
    if (!nop_br_op(ws, &ws->br2, &t->c, &ws->br1, 2u) ||
        !nop_br_op(ws, out, out, &ws->br2, 0u)) { return false; } }
  return true; }
static u32 nop_intern_model_rat(NopWs *ws, BigRat *br) {
  for (u32 k = 0u; k < ws->n_rats; k = k + 1u) {
    ws->br1.num = ws->rat_nums[k]; ws->br1.den = ws->rat_dens[k];
    i64 c = br_cmp(ws->pool, br, &ws->br1);
    if (c == -2) { ws->err = 1u; return NOP_NONE; }
    if (c == 0) { return ws->rat_eids[k]; } }
  if (ws->n_rats >= ws->cap_rats) {
    u32 want_r = ws->n_rats + 1u; u64 p = 0ULL;
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_nums), &ws->cap_rnum, want_r, 8ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_nums = reinterpret_cast<u64 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_dens), &ws->cap_rden, want_r, 8ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_dens = reinterpret_cast<u64 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->rat_eids), &ws->cap_rats, want_r, 4ULL);
    if (p == 0ULL) { return NOP_NONE; } ws->rat_eids = reinterpret_cast<u32 *>(p); }
  u32 idx = ws->n_rats; u32 eid = idx + 1u;
  ws->rat_eids[idx] = eid; ws->rat_nums[idx] = br->num; ws->rat_dens[idx] = br->den;
  ws->n_rats = idx + 1u; return eid; }
bool nop_build_model_eids(NopWs *ws) {
  if (ws->err != 0u) { return false; }
  TermArena const *ar = ws->arena; u32 nn = ar->n_nodes; u32 want = nn + 16u;
  if (want > ws->cap_veid) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->uf_parent), &ws->cap_ufp, want, 4ULL);
    if (p == 0ULL) { return false; } ws->uf_parent = reinterpret_cast<u32 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->uf_edge_lit), &ws->cap_ufelit, want, 4ULL);
    if (p == 0ULL) { return false; } ws->uf_edge_lit = reinterpret_cast<i32 *>(p);
    p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->val_eid), &ws->cap_veid, want, 4ULL);
    if (p == 0ULL) { return false; } ws->val_eid = reinterpret_cast<u32 *>(p); }
  ws->n_rats = 0u; ws->br0.num = BI_ZERO; ws->br0.den = BI_ONE;
  if (nop_intern_model_rat(ws, &ws->br0) == NOP_NONE) { return false; }
  for (u32 t = 0u; t < nn; t = t + 1u) {
    ws->val_eid[t] = NOP_NONE; ws->uf_parent[t] = t; ws->uf_edge_lit[t] = 0; }
  for (u32 i = 0u; i < ws->n_eqs; i = i + 1u) {
    u32 sk = ws->eq_recs[i].sort_kind; u32 bv = ws->eq_recs[i].bv;
    if ((sk != 4u && sk != 5u && sk != 9u) || ws->assign[bv] <= 0) { continue; }
    u32 u = ws->eq_recs[i].lhs_tid; u32 v = ws->eq_recs[i].rhs_tid;
    if (nop_uf_root(ws, u) == nop_uf_root(ws, v)) { continue; }
    u32 cur = u; u32 prev = v; i32 plit = bv_pos_lit(bv);
    while (true) {
      u32 nxt = ws->uf_parent[cur]; i32 nlit = ws->uf_edge_lit[cur];
      ws->uf_parent[cur] = prev; ws->uf_edge_lit[cur] = plit;
      if (nxt == cur) { break; }
      prev = cur; plit = nlit; cur = nxt; } }
  for (u32 t = 0u; t < nn; t = t + 1u) {
    if (ws->tr_done[t] == 0u) { continue; }
    u32 sid = ar->nodes[t].sort_id;
    if (sid == ar->sid_bool) {
      i32 l = ws->tid_to_lit[t]; ws->val_eid[t] = (l != 0 && lit_val(ws, l) > 0) ? 1u : 0u;
    } else if (is_arith_sid(ar, sid)) {
      if (!nop_eval_aff_br(ws, t, &ws->br0)) { return false; }
      u32 eid = nop_intern_model_rat(ws, &ws->br0);
      if (eid == NOP_NONE) { return false; }
      ws->val_eid[t] = eid; } else { ws->val_eid[t] = 0x10000000u + nop_uf_root(ws, t); } }
  return true; }
static bool nop_push_cand(NopWs *ws, u32 tid) {
  TermArena const *ar = ws->arena;
  if (tid == NOP_NONE || tid >= ar->n_nodes || !nop_term_is_closed(ws, tid)) { return true; }
  if (!nop_translate_subdag(ws, tid)) { return false; }
  for (u32 i = 0u; i < ws->n_cands; i = i + 1u) { if (ws->cands[i] == tid) { return true; } }
  if (ws->n_cands >= ws->cap_cands) {
    u32 wc = ws->n_cands + 1u;
    u64 p1 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cand_sorts), &ws->cap_csorts, wc, 4ULL);
    if (p1 == 0ULL) { return false; } ws->cand_sorts = reinterpret_cast<u32 *>(p1);
    u64 p0 = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cands), &ws->cap_cands, wc, 4ULL);
    if (p0 == 0ULL) { return false; } ws->cands = reinterpret_cast<u32 *>(p0); }
  ws->cands[ws->n_cands] = tid; ws->cand_sorts[ws->n_cands] = ar->nodes[tid].sort_id;
  ws->n_cands = ws->n_cands + 1u; return true; }
static bool nop_collect_cands(NopWs *ws) {
  TermArena *ar = ws->arena; ws->n_cands = 0u;
  nop_push_cand(ws, ar->tid_false); nop_push_cand(ws, ar->tid_true);
  if (ar->sid_int != NOP_NONE) {
    auto z0 = arena_mk_int_u64(*ar, 0ULL, false); auto z1 = arena_mk_int_u64(*ar, 1ULL, false);
    auto zn = arena_mk_int_u64(*ar, 1ULL, true);  auto z2 = arena_mk_int_u64(*ar, 2ULL, false);
    if (z0.is_ok()) { nop_push_cand(ws, z0.value_unchecked()); }
    if (z1.is_ok()) { nop_push_cand(ws, z1.value_unchecked()); }
    if (zn.is_ok()) { nop_push_cand(ws, zn.value_unchecked()); }
    if (z2.is_ok()) { nop_push_cand(ws, z2.value_unchecked()); } }
  if (ar->sid_real != NOP_NONE) {
    auto r0 = arena_mk_real_lit(*ar, false, 0ULL, 1ULL);
    auto r1 = arena_mk_real_lit(*ar, false, 1ULL, 1ULL);
    auto rn = arena_mk_real_lit(*ar, true,  1ULL, 1ULL);
    auto rh = arena_mk_real_lit(*ar, false, 1ULL, 2ULL);
    if (r0.is_ok()) { nop_push_cand(ws, r0.value_unchecked()); }
    if (r1.is_ok()) { nop_push_cand(ws, r1.value_unchecked()); }
    if (rn.is_ok()) { nop_push_cand(ws, rn.value_unchecked()); }
    if (rh.is_ok()) { nop_push_cand(ws, rh.value_unchecked()); } }
  u32 snap_nn = ar->n_nodes;
  for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
    for (u32 t = 0u; t < snap_nn && ws->n_cands < 512u; t = t + 1u) {
      if (t >= ws->cap_tr_done || ws->tr_done[t] == 0u) { continue; }
      u32 sid = ar->nodes[t].sort_id; NodeOp op = node_op(ar->nodes[t]);
      if (sid == ar->sid_bool) { continue; }
      if (pass == 0u && t < ws->cap_veid) {
        bool dup = false;
        for (u32 k = 0u; k < ws->n_cands; k = k + 1u) {
          u32 ct = ws->cands[k];
          if (ws->cand_sorts[k] == sid && ct < ws->cap_veid &&
              ws->val_eid[ct] == ws->val_eid[t]) { dup = true; break; } }
        if (dup) { continue; } }
      nop_push_cand(ws, t);
      if (pass == 0u && sid == ar->sid_int &&
          (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) && ar->nodes[t].a1 <= 1u) {
        u64 mag = (ar->nodes[t].a1 == 0u) ? 0ULL : ar->lits[ar->nodes[t].a0];
        if (mag < 0x100000000000ULL) {
          i64 v = (op == NodeOp::INT_NEG) ? -static_cast<i64>(mag) : static_cast<i64>(mag);
          for (i64 d = -1; d <= 1; d = d + 2) {
            i64 nv = v + d; bool ng = (nv < 0);
            auto ir = arena_mk_int_u64(*ar, ng ? static_cast<u64>(-nv) : static_cast<u64>(nv), ng);
            if (ir.is_ok()) { nop_push_cand(ws, ir.value_unchecked()); } } } } } }
  return nop_build_model_eids(ws); }
static i32 nop_find_bvar_idx(const u32 *bsyms, u32 nv, u32 sym_id) {
  for (u32 i = 0u; i < nv; i = i + 1u) { if (bsyms[i] == sym_id) { return static_cast<i32>(i); } }
  return -1; }
static bool nop_match_leaf(NopWs *ws, u32 pc, u32 gc, const u32 *bsyms, u32 nv) {
  TermArena const *ar = ws->arena; NodeRec const &pcn = ar->nodes[pc];
  if (node_op(pcn) == NodeOp::SYM_REF && sym_kind(ar->syms[pcn.a0]) == SymKind::VAR) {
    i32 bi = nop_find_bvar_idx(bsyms, nv, pcn.a0);
    if (bi < 0) { return false; }
    if (ws->targ_scr[bi] == NOP_NONE) { ws->targ_scr[bi] = gc; return true; }
    return ws->val_eid[ws->targ_scr[bi]] == ws->val_eid[gc]; }
  return pc < ws->cap_tr_done && ws->tr_done[pc] != 0u && ws->val_eid[pc] == ws->val_eid[gc]; }
static bool nop_match_pat_node(NopWs *ws, u32 pat_tid, u32 g_tid, const u32 *bsyms, u32 nv) {
  TermArena const *ar = ws->arena;
  if (ar->nodes[pat_tid].sort_id != ar->nodes[g_tid].sort_id) { return false; }
  for (u32 k = 0u; k < nv; k = k + 1u) { ws->em_sv1[k] = ws->targ_scr[k]; }
  ws->em_stk_p[0] = pat_tid; ws->em_stk_g[0] = g_tid; u32 sp = 1u;
  while (sp > 0u) {
    sp = sp - 1u; u32 pt = ws->em_stk_p[sp]; u32 gt = ws->em_stk_g[sp];
    NodeRec const &pn = ar->nodes[pt]; NodeOp pop = node_op(pn);
    if (pn.sort_id != ar->nodes[gt].sort_id) {
      for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
      return false; }
    if ((pop == NodeOp::SYM_REF && sym_kind(ar->syms[pn.a0]) == SymKind::VAR) ||
        (pt < ws->cap_tr_done && ws->tr_done[pt] != 0u)) {
      if (!nop_match_leaf(ws, pt, gt, bsyms, nv)) {
        for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
        return false; }
      continue; }
    if (pop == NodeOp::SYM_APP) {
      u32 psy = ar->pool[pn.a0]; u32 pna = pn.a1 - 1u; u32 found_a = NOP_NONE;
      NodeRec const &gn = ar->nodes[gt];
      if (node_op(gn) == NodeOp::SYM_APP && ar->pool[gn.a0] == psy && gn.a1 == pn.a1) {
        found_a = gt;
      } else if (ws->sym_app_head != nullptr && psy < ws->n_sym_map) {
        u32 geid = ws->val_eid[gt];
        for (u32 ai = ws->sym_app_head[psy]; ai != NOP_NONE; ai = ws->app_next[ai]) {
          NopAppRec const &ap = ws->uf_apps[ai];
          if (ap.n_args == pna && ws->val_eid[ap.tid] == geid) { found_a = ap.tid; break; } } }
      if (found_a == NOP_NONE || sp + pna > 64u) {
        for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
        return false; }
      NodeRec const &fn = ar->nodes[found_a];
      for (u32 m = 0u; m < pna; m = m + 1u) {
        ws->em_stk_p[sp] = ar->pool[pn.a0 + 1u + m];
        ws->em_stk_g[sp] = ar->pool[fn.a0 + 1u + m]; sp = sp + 1u; }
    } else if (pop == NodeOp::DT_TESTER) {
      u32 found_sc = NOP_NONE; NodeRec const &gn = ar->nodes[gt];
      if (node_op(gn) == NodeOp::DT_TESTER && gn.a0 == pn.a0) { found_sc = gn.a1; }
      else {
        u32 geid = ws->val_eid[gt];
        for (u32 i = 0u; i < ws->n_dt_tests; i = i + 1u) {
          if (ws->dt_tests[i].csym == pn.a0 && ws->val_eid[ws->dt_tests[i].tid] == geid) {
            found_sc = ws->dt_tests[i].scrut_tid; break; } } }
      if (found_sc == NOP_NONE || sp + 1u > 64u) {
        for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
        return false; }
      ws->em_stk_p[sp] = pn.a1; ws->em_stk_g[sp] = found_sc; sp = sp + 1u;
    } else if (pop == NodeOp::ARRAY_SELECT) {
      u32 found_s = NOP_NONE; u32 geid = ws->val_eid[gt];
      for (u32 s = 0u; s < ws->n_sels; s = s + 1u) {
        if (ws->arr_sels[s].sel_tid == gt || ws->val_eid[ws->arr_sels[s].sel_tid] == geid) {
          found_s = s; break; } }
      if (found_s == NOP_NONE || sp + 2u > 64u) {
        for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
        return false; }
      ws->em_stk_p[sp] = pn.a0; ws->em_stk_g[sp] = ws->arr_sels[found_s].arr_tid; sp = sp + 1u;
      ws->em_stk_p[sp] = pn.a1; ws->em_stk_g[sp] = ws->arr_sels[found_s].idx_tid; sp = sp + 1u;
    } else {
      NodeRec const &gn = ar->nodes[gt]; u32 pnc = nop_nch(ar, pt);
      if (node_op(gn) != pop || nop_nch(ar, gt) != pnc || sp + pnc > 64u) {
        for (u32 k = 0u; k < nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv1[k]; }
        return false; }
      for (u32 m = 0u; m < pnc; m = m + 1u) {
        ws->em_stk_p[sp] = nop_ch(ar, pt, m); ws->em_stk_g[sp] = nop_ch(ar, gt, m); sp = sp + 1u; }
    } }
  return true; }
static bool nop_try_emit_inst(NopWs *ws, u32 qi, bool only_if_violated) {
  if (ws->err != 0u || qi >= ws->n_quants) { return false; }
  TermArena *ar = ws->arena;
  u32 nv = ws->quants[qi].nv; u32 q_tid = ws->quants[qi].q_tid;
  u32 q_boff = ws->quants[qi].bsym_off; u32 q_body = ws->quants[qi].body_tid;
  u32 q_ex = ws->quants[qi].is_exists; u32 q_nest = ws->quants[qi].has_nested;
  if (nv > 72u) { return false; }
  if ((q_nest & 1u) != 0u && ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; return false; }
  for (u32 k = 0u; k < nv; k = k + 1u) {
    u32 tk = ws->targ_scr[k]; u32 bsym = ws->q_bsyms[q_boff + k];
    if (tk == NOP_NONE || tk >= ar->n_nodes ||
        ar->nodes[tk].sort_id != ar->syms[bsym].ret_sort) { return false; }
    ws->bsym_scr[k] = bsym; }
  u64 h = fx_mix64(FX_SEED, static_cast<u64>(q_tid));
  for (u32 k = 0u; k < nv; k = k + 1u) { h = fx_mix64(h, static_cast<u64>(ws->targ_scr[k])); }
  if (!only_if_violated && !nop_dedup_insert(ws, static_cast<u64>(q_tid), h, DEDUP_INST)) {
    return false; }
  auto sr = arena_subst_dag(*ar, q_body, ws->bsym_scr, ws->targ_scr, nv);
  if (!sr.is_ok()) { ws->err = 1u; return false; }
  u32 inst_tid = sr.value_unchecked();
  if (!nop_translate_subdag(ws, inst_tid) || ws->err != 0u) { return false; }
  if (inst_tid >= ws->cap_t2lit || q_tid >= ws->cap_t2lit) { return false; }
  i32 qlit = nop_cpcp_pos_lit(ws, q_tid); i32 ilit = ws->tid_to_lit[inst_tid];
  if (qlit == 0 || ilit == 0 || lit_to_bv(ilit) >= ws->cap_sat) { return false; }
  if (only_if_violated) {
    i8 iv = lit_val(ws, ilit);
    if ((q_ex == 0u && iv > 0) || (q_ex != 0u && iv < 0)) { return false; }
    if (!nop_dedup_insert(ws, static_cast<u64>(q_tid), h, DEDUP_INST)) { return false; } }
  ws->total_insts = ws->total_insts + 1u;
  if (ws->unprov_sat_only != 0u || (q_nest & 1u) != 0u) {
    ws->unprov_sat_only = 1u;
    ws->unit4[0] = (q_ex == 0u) ? -qlit : -nop_cpcp_pos_lit(ws, inst_tid);
    ws->unit4[1] = (q_ex == 0u) ? ilit : qlit; return nop_add_clause(ws, ws->unit4, 2u); }
  u32 opc = (q_ex == 0u) ? STEP_INST : STEP_SKOL; u32 concl = NOP_NONE;
  if (q_ex == 0u) {
    concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, q_tid), inst_tid);
    ws->unit4[0] = -qlit; ws->unit4[1] = ilit;
  } else {
    i32 p_inst = nop_cpcp_pos_lit(ws, inst_tid);
    if (p_inst == 0) { return false; }
    concl = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, inst_tid), q_tid);
    ws->unit4[0] = -p_inst; ws->unit4[1] = qlit; }
  ws->u32_scr[0] = q_tid;
  for (u32 k = 0u; k < nv; k = k + 1u) { ws->u32_scr[1u + k] = ws->targ_scr[k]; }
  return concl != NOP_NONE &&
         nop_cpcp_push_step(ws, opc, concl, 0u, ws->u32_scr, nv + 1u) &&
         nop_cpcp_add_base_cl(ws, ws->unit4, 2u) && nop_add_clause(ws, ws->unit4, 2u); }
static void nop_auto_find_triggers(NopWs *ws, u32 qi) {
  if (ws->err != 0u || qi >= ws->n_quants) { return; }
  TermArena const *ar = ws->arena;
  u32 q_np = ws->quants[qi].n_pats; u32 q_nv = ws->quants[qi].nv;
  u32 q_body = ws->quants[qi].body_tid; u32 q_boff = ws->quants[qi].bsym_off;
  if (q_np > 0u || q_nv > 8u || q_body >= ar->n_nodes) { return; }
  u32 best_t = NOP_NONE; u32 best_cov = 0u;
  for (u32 t = 0u; t <= q_body; t = t + 1u) {
    NodeOp op = node_op(ar->nodes[t]);
    if (op != NodeOp::SYM_APP && op != NodeOp::ARRAY_SELECT && op != NodeOp::DT_TESTER) {
      continue; }
    u32 mask = 0u; bool other_var = false; u32 nc = nop_nch(ar, t);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = nop_ch(ar, t, k); NodeOp cop = node_op(ar->nodes[ch]);
      if (cop == NodeOp::SYM_REF && sym_kind(ar->syms[ar->nodes[ch].a0]) == SymKind::VAR) {
        i32 bi = nop_find_bvar_idx(ws->q_bsyms + q_boff, q_nv, ar->nodes[ch].a0);
        if (bi >= 0) { mask = mask | (1u << static_cast<u32>(bi)); } else { other_var = true; }
      } else if (cop == NodeOp::SYM_APP) {
        u32 snc = nop_nch(ar, ch);
        for (u32 j = 0u; j < snc; j = j + 1u) {
          u32 sc = nop_ch(ar, ch, j);
          if (node_op(ar->nodes[sc]) == NodeOp::SYM_REF &&
              sym_kind(ar->syms[ar->nodes[sc].a0]) == SymKind::VAR) {
            i32 bi2 = nop_find_bvar_idx(ws->q_bsyms + q_boff, q_nv, ar->nodes[sc].a0);
            if (bi2 >= 0) { mask = mask | (1u << static_cast<u32>(bi2)); }
            else { other_var = true; } } } } }
    if (other_var || mask == 0u) { continue; }
    u32 cov = 0u; for (u32 b = 0u; b < q_nv; b = b + 1u) { cov = cov + ((mask >> b) & 1u); }
    if (cov > best_cov) { best_cov = cov; best_t = t; } }
  if (best_t != NOP_NONE && best_cov == q_nv) {
    if (ws->n_q_pats >= ws->cap_q_pats) {
      u64 pp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->q_pats),
                              &ws->cap_q_pats, ws->n_q_pats + 4u, 4ULL);
      if (pp == 0ULL) { return; }
      ws->q_pats = reinterpret_cast<u32 *>(pp); }
    u32 poff = ws->n_q_pats; ws->q_pats[poff] = best_t; ws->n_q_pats = poff + 1u;
    ws->quants[qi].pat_off = poff; ws->quants[qi].n_pats = 1u;
    if (ws->n_trigs >= ws->cap_trigs) {
      u64 tp = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->trigs),
                              &ws->cap_trigs, ws->n_trigs + 1u, sizeof(NopTrigRec));
      if (tp == 0ULL) { return; }
      ws->trigs = reinterpret_cast<NopTrigRec *>(tp); }
    u32 ti = ws->n_trigs; ws->trigs[ti].q_idx = qi; ws->trigs[ti].pat_off = poff;
    ws->trigs[ti].n_pats = 1u; ws->trigs[ti].pad = 0u; ws->n_trigs = ti + 1u; } }
static u32 nop_match_trig_group(NopWs *ws, u32 qi, u32 poff, u32 np, u32 q_lim) {
  TermArena const *ar = ws->arena;
  u32 q_boff = ws->quants[qi].bsym_off; u32 q_nv = ws->quants[qi].nv;
  u32 added = 0u; u32 p0 = ws->q_pats[poff]; NodeRec const &pn0 = ar->nodes[p0];
  NodeOp op0 = node_op(pn0);
  if (op0 == NodeOp::SYM_APP) {
    u32 sy0 = ar->pool[pn0.a0];
    if (ws->sym_app_head == nullptr || sy0 >= ws->n_sym_map) { return 0u; }
    for (u32 ai = ws->sym_app_head[sy0]; ai != NOP_NONE && added < q_lim && ws->err == 0u;
         ai = ws->app_next[ai]) {
      u32 g0 = ws->uf_apps[ai].tid;
      for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = NOP_NONE; }
      if (!nop_match_pat_node(ws, p0, g0, ws->q_bsyms + q_boff, q_nv)) { continue; }
      if (np == 1u) {
        if (nop_try_emit_inst(ws, qi, ws->inst_rounds >= 8u)) { added = added + 1u; }
      } else if (np == 2u) {
        u32 p1 = ws->q_pats[poff + 1u]; NodeRec const &pn1 = ar->nodes[p1];
        NodeOp op1 = node_op(pn1);
        for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->em_sv0[k] = ws->targ_scr[k]; }
        if (op1 == NodeOp::SYM_APP) {
          u32 sy1 = ar->pool[pn1.a0];
          if (sy1 >= ws->n_sym_map) { continue; }
          for (u32 a1 = ws->sym_app_head[sy1]; a1 != NOP_NONE && added < q_lim && ws->err == 0u;
               a1 = ws->app_next[a1]) {
            for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv0[k]; }
            if (nop_match_pat_node(ws, p1, ws->uf_apps[a1].tid, ws->q_bsyms + q_boff, q_nv)) {
              if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; } } }
        } else if (op1 == NodeOp::DT_TESTER) {
          for (u32 a1 = 0u; a1 < ws->n_dt_tests && added < q_lim && ws->err == 0u; a1 = a1 + 1u) {
            if (ws->dt_tests[a1].csym != pn1.a0) { continue; }
            for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv0[k]; }
            if (nop_match_pat_node(ws, p1, ws->dt_tests[a1].tid, ws->q_bsyms + q_boff, q_nv)) {
              if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; } } }
        } else if (op1 == NodeOp::ARRAY_SELECT) {
          for (u32 a1 = 0u; a1 < ws->n_sels && added < q_lim && ws->err == 0u; a1 = a1 + 1u) {
            for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = ws->em_sv0[k]; }
            if (nop_match_pat_node(ws, p1, ws->arr_sels[a1].sel_tid, ws->q_bsyms + q_boff, q_nv)) {
              if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; } } } } } }
    return added; }
  u32 np0 = (op0 == NodeOp::ARRAY_SELECT) ? ws->n_sels
          : ((op0 == NodeOp::DT_TESTER) ? ws->n_dt_tests : 0u);
  for (u32 a0 = 0u; a0 < np0 && added < q_lim && ws->err == 0u; a0 = a0 + 1u) {
    u32 g0 = (op0 == NodeOp::ARRAY_SELECT) ? ws->arr_sels[a0].sel_tid : ws->dt_tests[a0].tid;
    for (u32 k = 0u; k < q_nv; k = k + 1u) { ws->targ_scr[k] = NOP_NONE; }
    if (!nop_match_pat_node(ws, p0, g0, ws->q_bsyms + q_boff, q_nv)) { continue; }
    if (np == 1u && nop_try_emit_inst(ws, qi, ws->inst_rounds >= 8u)) { added = added + 1u; } }
  return added; }
bool nop_instantiate_round(NopWs *ws, u32 max_inst) {
  if (ws->n_quants == 0u || ws->err != 0u) { return false; }
  TermArena *ar = ws->arena; u32 added = 0u; u32 nq_snap = ws->n_quants;
  ws->need_sat_wit = 0u; ws->sat_incomplete = 0u;
  for (u32 qi = 0u; qi < nq_snap && ws->err == 0u; qi = qi + 1u) {
    nop_auto_find_triggers(ws, qi); }
  u32 nt_snap = ws->n_trigs;
  if (nt_snap > 0u) {
    u32 start_ti = ws->trig_cursor % nt_snap;
    for (u32 off = 0u; off < nt_snap && added < max_inst && ws->err == 0u; off = off + 1u) {
      u32 ti = (start_ti + off) % nt_snap;
      ws->trig_cursor = (ti + 1u) % nt_snap;
      u32 qi = ws->trigs[ti].q_idx;
      if (qi >= nq_snap) { continue; }
      u32 q_tid = ws->quants[qi].q_tid; u32 q_ex = ws->quants[qi].is_exists;
      u32 q_nest = ws->quants[qi].has_nested;
      if (q_tid >= ws->cap_t2lit) { continue; }
      i32 qlit = ws->tid_to_lit[q_tid];
      if (qlit == 0 || lit_to_bv(qlit) >= ws->cap_sat) { continue; }
      i8 qval = lit_val(ws, qlit);
      bool univ_pol = (q_ex == 0u && qval > 0) || (q_ex != 0u && qval < 0);
      if (!univ_pol) { continue; }
      if ((q_nest & 1u) != 0u && ws->unprov_sat_only == 0u) {
        ws->sat_incomplete = 1u; ws->need_sat_wit = 1u; continue; }
      u32 rem = max_inst - added; u32 q_lim = (rem < 12u) ? rem : 12u;
      added = added + nop_match_trig_group(ws, qi, ws->trigs[ti].pat_off,
                                           ws->trigs[ti].n_pats, q_lim); } }
  if (added > 0u) {
    ws->inst_rounds = ws->inst_rounds + 1u;
    if (ws->unprov_sat_only != 0u) { ws->sat_incomplete = 1u; }
    return true; }
  if (!nop_collect_cands(ws) || ws->err != 0u) { ws->sat_incomplete = 1u; return false; }
  for (u32 qi = 0u; qi < nq_snap && added < max_inst && ws->err == 0u; qi = qi + 1u) {
    u32 q_tid = ws->quants[qi].q_tid; u32 q_body = ws->quants[qi].body_tid;
    u32 q_boff = ws->quants[qi].bsym_off; u32 q_nv = ws->quants[qi].nv;
    u32 q_ex = ws->quants[qi].is_exists; u32 q_nest = ws->quants[qi].has_nested;
    u32 q_np = ws->quants[qi].n_pats;
    if (q_tid >= ws->cap_t2lit) { continue; }
    i32 qlit = ws->tid_to_lit[q_tid];
    if (qlit == 0 || lit_to_bv(qlit) >= ws->cap_sat) { continue; }
    i8 qval = lit_val(ws, qlit);
    if (qval == 0) { ws->sat_incomplete = 1u; added = added + 1u; continue; }
    bool univ_pol = (q_ex == 0u && qval > 0) || (q_ex != 0u && qval < 0);
    if (!univ_pol) {
      if ((q_ex != 0u && qval > 0) || (q_ex == 0u && qval < 0)) {
        if (ws->unprov_sat_only == 0u) { ws->need_sat_wit = 1u; continue; }
        if (q_nv > 3u) { ws->sat_incomplete = 1u; continue; }
        bool ok_dom = true; u32 tot = 1u;
        for (u32 v = 0u; v < q_nv; v = v + 1u) {
          ws->qi_vs[v] = ar->syms[ws->q_bsyms[q_boff + v]].ret_sort; u32 c = 0u;
          for (u32 i = 0u; i < ws->n_cands && c < 12u; i = i + 1u) {
            if (ws->cand_sorts[i] == ws->qi_vs[v]) {
              ws->qi_vl[v * 32u + c] = ws->cands[i]; c = c + 1u; } }
          if (c == 0u) { ok_dom = false; break; }
          ws->qi_vc[v] = c; ws->qi_vi[v] = 0u; tot = tot * c; }
        if (!ok_dom || tot > 64u) { ws->sat_incomplete = 1u; continue; }
        bool already_sat = false; u32 clen = 1u; ws->wit_scr[0] = (q_ex != 0u) ? -qlit : qlit;
        for (u32 st = 0u; st < tot && ws->err == 0u; st = st + 1u) {
          for (u32 v = 0u; v < q_nv; v = v + 1u) {
            ws->bsym_scr[v] = ws->q_bsyms[q_boff + v];
            ws->targ_scr[v] = ws->qi_vl[v * 32u + ws->qi_vi[v]]; }
          auto sr = arena_subst_dag(*ar, q_body, ws->bsym_scr, ws->targ_scr, q_nv);
          if (!sr.is_ok() || !nop_translate_subdag(ws, sr.value_unchecked()) || ws->err != 0u) {
            ws->sat_incomplete = 1u; break; }
          u32 stid = sr.value_unchecked();
          i32 il = (stid < ws->cap_t2lit) ? ws->tid_to_lit[stid] : 0;
          if (il == 0 || lit_to_bv(il) >= ws->cap_sat) { ws->sat_incomplete = 1u; break; }
          i32 wlit = (q_ex != 0u) ? il : -il;
          if (lit_val(ws, wlit) > 0) { already_sat = true; break; }
          ws->wit_scr[clen] = wlit; clen = clen + 1u; u32 carry = 1u;
          for (u32 v = 0u; v < q_nv && carry != 0u; v = v + 1u) {
            ws->qi_vi[v] = ws->qi_vi[v] + 1u;
            if (ws->qi_vi[v] < ws->qi_vc[v]) { carry = 0u; } else { ws->qi_vi[v] = 0u; } } }
        if (!already_sat && ws->sat_incomplete == 0u) {
          u64 kh = static_cast<u64>(q_tid) | (static_cast<u64>(tot) << 32ULL);
          if (nop_dedup_insert(ws, kh, 0xABCDULL, DEDUP_INST)) {
            nop_add_clause(ws, ws->wit_scr, clen); added = added + 1u;
          } else { ws->sat_incomplete = 1u; } } }
      continue; }
    if (q_nest != 0u) {
      ws->sat_incomplete = 1u;
      if ((q_nest & 1u) != 0u && ws->unprov_sat_only == 0u) {
        ws->need_sat_wit = 1u; continue; } }
    if (q_nv <= 4u) {
      bool ok_dom = true;
      u32 cap_per = (q_nv == 1u) ? 32u : ((q_nv == 2u) ? 12u : ((q_nv == 3u) ? 5u : 3u));
      bool inf_dom = false;
      for (u32 v = 0u; v < q_nv; v = v + 1u) {
        u32 vs = ar->syms[ws->q_bsyms[q_boff + v]].ret_sort; u32 c = 0u;
        if (vs != ar->sid_bool) { inf_dom = true; }
        for (u32 i = 0u; i < ws->n_cands && c < cap_per; i = i + 1u) {
          if (ws->cand_sorts[i] == vs) { ws->qi_vl[v * 32u + c] = ws->cands[i]; c = c + 1u; } }
        if (c == 0u) { ok_dom = false; break; }
        ws->qi_vc[v] = c; ws->qi_vi[v] = 0u; }
      if (q_np == 0u && inf_dom) { ws->sat_incomplete = 1u; }
      if (!ok_dom) { ws->sat_incomplete = 1u; continue; }
      u32 lim = 1u; for (u32 v = 0u; v < q_nv; v = v + 1u) { lim = lim * ws->qi_vc[v]; }
      u32 q_lim = added + 8u; if (q_lim > max_inst) { q_lim = max_inst; }
      u32 checked = 0u;
      for (u32 st = 0u; st < lim && added < q_lim && ws->err == 0u; st = st + 1u) {
        checked = checked + 1u;
        for (u32 v = 0u; v < q_nv; v = v + 1u) {
          ws->targ_scr[v] = ws->qi_vl[v * 32u + ws->qi_vi[v]]; }
        if (nop_try_emit_inst(ws, qi, true)) { added = added + 1u; }
        u32 carry = 1u;
        for (u32 v = 0u; v < q_nv && carry != 0u; v = v + 1u) {
          ws->qi_vi[v] = ws->qi_vi[v] + 1u;
          if (ws->qi_vi[v] < ws->qi_vc[v]) { carry = 0u; } else { ws->qi_vi[v] = 0u; } } }
      if (checked < lim) { ws->sat_incomplete = 1u; }
    } else if (q_np == 0u) { ws->sat_incomplete = 1u; } }
  if (ws->unprov_sat_only != 0u) { ws->sat_incomplete = 1u; }
  if (added > 0u) { ws->inst_rounds = ws->inst_rounds + 1u; }
  return added > 0u; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_theories "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
bool nop_check_neq_model(NopWs *ws) {
  TermArena *ar = ws->arena; u32 snap_eq = ws->n_eqs; u32 added = 0u;
  for (u32 i = 0u; i < snap_eq && added < 32u; i = i + 1u) {
    u32 sk = ws->eq_recs[i].sort_kind; u32 bv = ws->eq_recs[i].bv;
    if (ws->assign[bv] >= 0) { continue; }
    u32 u = ws->eq_recs[i].lhs_tid; u32 v = ws->eq_recs[i].rhs_tid;
    if (ws->val_eid[u] != ws->val_eid[v]) { continue; }
    if (sk == 4u || sk == 5u || sk == 9u) {
      if (nop_emit_uf_path_eq(ws, u, v, bv_pos_lit(bv))) { added = added + 1u; }
      continue; }
    if (sk != 1u && sk != 2u) { continue; }
    if (!nop_dedup_insert(ws, u, v, DEDUP_NEQ)) { continue; }
    NodeOp lt_op = (ar->nodes[u].sort_id == ar->sid_real) ? NodeOp::REAL_LT : NodeOp::INT_LT;
    auto lr = arena_mk_binary(*ar, lt_op, u, v, ar->sid_bool);
    auto gr = arena_mk_binary(*ar, lt_op, v, u, ar->sid_bool);
    if (!lr.is_ok() || !gr.is_ok()) { ws->err = 1u; return true; }
    u32 lt_t = lr.value_unchecked(); u32 gt_t = gr.value_unchecked();
    if (!nop_ensure_tid_cap(ws, gt_t + 2u)) { return true; }
    u32 blt = nop_mk_cmp_bvar(ws, lt_t, u, v, true);
    u32 bgt = nop_mk_cmp_bvar(ws, gt_t, v, u, true);
    if (blt == NOP_NONE || bgt == NOP_NONE) { ws->err = 1u; return true; }
    ws->tid_to_lit[lt_t] = bv_pos_lit(blt); ws->tr_done[lt_t] = 1u;
    ws->tid_to_lit[gt_t] = bv_pos_lit(bgt); ws->tr_done[gt_t] = 1u;
    u32 tri = nop_mk_or3_tid(ws, ws->bvars[bv].tid, lt_t, gt_t);
    ws->unit4[0] = bv_pos_lit(bv); ws->unit4[1] = bv_pos_lit(blt); ws->unit4[2] = bv_pos_lit(bgt);
    if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 3u); }
    else if (!nop_cpcp_assume_taut(ws, tri, ws->unit4, 3u)) { ws->err = 1u; return true; }
    added = added + 1u; }
  return added > 0u; }
bool nop_check_dist_model(NopWs *ws) {
  TermArena *ar = ws->arena;
  for (u32 d = 0u; d < ws->n_dists; d = d + 1u) {
    u32 tid = ws->dists[d].tid; u32 bv = ws->dists[d].bv; u32 nc = nop_nch(ar, tid);
    if (ws->assign[bv] > 0) {
      for (u32 i = 0u; i < nc; i = i + 1u) {
        u32 ci = nop_ch(ar, tid, i);
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          u32 cj = nop_ch(ar, tid, j);
          if (ws->val_eid[ci] != ws->val_eid[cj]) { continue; }
          if (!nop_dedup_insert(ws, (static_cast<u64>(tid) << 32) | i, j, DEDUP_DIST)) { continue; }
          i32 eql = nop_mk_eq_lit(ws, ci, cj);
          if (eql <= 0) { ws->err = 1u; return true; }
          ws->unit4[0] = bv_neg_lit(bv); ws->unit4[1] = -eql;
          if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->unit4, 2u); return true; }
          u32 ft = nop_mk_or2_tid(ws, nop_mk_not_tid(ws, tid),
                                  nop_mk_not_tid(ws, ws->bvars[lit_to_bv(eql)].tid));
          if (!nop_cpcp_assume_taut(ws, ft, ws->unit4, 2u)) { ws->err = 1u; }
          return true; } }
    } else if (ws->assign[bv] < 0 && nc <= 16u) {
      bool any_eq = false;
      for (u32 i = 0u; i < nc && !any_eq; i = i + 1u) {
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          if (ws->val_eid[nop_ch(ar, tid, i)] == ws->val_eid[nop_ch(ar, tid, j)]) { any_eq = true; }
        } }
      if (any_eq) { continue; }
      if (!nop_dedup_insert(ws, tid, 0xDEADULL, DEDUP_DIST)) { continue; }
      u32 np = (nc * (nc - 1u)) / 2u;
      if (!nop_ensure_conf_scr(ws, np + 2u) || !nop_ensure_aux_u32(ws, np + 2u)) { return true; }
      ws->conf_scr[0] = bv_pos_lit(bv); ws->aux_u32[0] = tid; u32 k = 1u;
      for (u32 i = 0u; i < nc; i = i + 1u) {
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          i32 eql = nop_mk_eq_lit(ws, nop_ch(ar, tid, i), nop_ch(ar, tid, j));
          if (eql <= 0) { ws->err = 1u; return true; }
          ws->conf_scr[k] = eql; ws->aux_u32[k] = ws->bvars[lit_to_bv(eql)].tid; k = k + 1u; } }
      if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->conf_scr, k); return true; }
      u32 ft = (k == 2u) ? nop_mk_or2_tid(ws, ws->aux_u32[0], ws->aux_u32[1]) : NOP_NONE;
      if (k > 2u) {
        auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(ws->aux_u32, k), ar->sid_bool);
        if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
          ft = pr.value_unchecked(); } }
      if (!nop_cpcp_assume_taut(ws, ft, ws->conf_scr, k)) { ws->err = 1u; }
      return true; } }
  return false; }
static bool nop_emit_cc_cong(NopWs *ws, u32 ia, u32 ib, const i32 *cl_lits, u32 clen) {
  TermArena *ar = ws->arena;
  NopAppRec const &a = ws->uf_apps[ia]; NopAppRec const &b = ws->uf_apps[ib];
  if (clen < 1u || a.n_args == 0u || !nop_ensure_aux_u32(ws, clen + 16u)) {
    ws->err = 1u; return false; }
  u32 *dtids = ws->aux_u32; u32 *leaves = ws->aux_u32 + clen; u32 *aidx = leaves + 6u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    i32 lk = cl_lits[k]; u32 atid = ws->bvars[lit_to_bv(lk)].tid;
    dtids[k] = (lk > 0) ? atid : nop_mk_not_tid(ws, atid);
    if (dtids[k] == NOP_NONE) { return false; } }
  u32 concl = (clen == 1u) ? dtids[0] : ((clen == 2u) ? nop_mk_or2_tid(ws, dtids[0], dtids[1])
                                                      : NOP_NONE);
  if (clen > 2u) {
    auto r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, clen), ar->sid_bool);
    if (r.is_ok() && nop_ensure_tid_cap(ws, r.value_unchecked() + 1u)) {
      concl = r.value_unchecked(); } }
  if (concl == NOP_NONE) { return false; }
  if (a.n_args > 2u) {
    return nop_cpcp_assume_taut(ws, concl, cl_lits, clen); }
  u32 nl = 0u; u32 neq = 0u;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
    u32 la = NOP_NONE; u32 lb = NOP_NONE;
    for (u32 x = 0u; x < nl; x = x + 1u) {
      if (leaves[x] == ua) { la = x; }
      if (leaves[x] == ub) { lb = x; } }
    if (la == NOP_NONE) { la = nl; leaves[nl] = ua; nl = nl + 1u; }
    if (ub == ua) { lb = la; } else if (lb == NOP_NONE) { lb = nl; leaves[nl] = ub; nl += 1u; }
    aidx[m] = la; aidx[2u + m] = lb;
    if (la != lb) { neq = neq + 1u; } }
  u32 u_a = nl; u32 u_b = nl + 1u; u32 n_cc = nl + 2u; u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * neq) * 4u;
  u32 map_off = cc_off + cc_len; u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (end_off > ws->cap_cert_aux) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, end_off, 1ULL);
    if (p == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(p); }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = 0u; }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL, 0x31304343u); write_u32_le(cp + 4ULL, n_cc);
  write_u32_le(cp + 8ULL, neq);         write_u32_le(cp + 16ULL, u_a);
  write_u32_le(cp + 20ULL, u_b);
  for (u32 u = 0u; u < nl; u = u + 1u) {
    write_u32_le(cp + static_cast<u64>(6u + 4u * u + 1u) * 4ULL, leaves[u]);
    write_u32_le(mp + static_cast<u64>(u) * 4ULL, leaves[u]); }
  u8 *pa = cp + static_cast<u64>(6u + 4u * u_a) * 4ULL;
  write_u32_le(pa + 0ULL, a.n_args); write_u32_le(pa + 4ULL, a.sym_id);
  write_u32_le(pa + 8ULL, aidx[0]);  write_u32_le(pa + 12ULL, (a.n_args == 2u) ? aidx[1] : 0u);
  write_u32_le(mp + static_cast<u64>(u_a) * 4ULL, a.tid);
  u8 *pb = cp + static_cast<u64>(6u + 4u * u_b) * 4ULL;
  write_u32_le(pb + 0ULL, b.n_args); write_u32_le(pb + 4ULL, b.sym_id);
  write_u32_le(pb + 8ULL, aidx[2]);  write_u32_le(pb + 12ULL, (b.n_args == 2u) ? aidx[3] : 0u);
  write_u32_le(mp + static_cast<u64>(u_b) * 4ULL, b.tid); u32 ep = 6u + 4u * n_cc;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    if (aidx[m] != aidx[2u + m]) {
      write_u32_le(cp + static_cast<u64>(ep) * 4ULL, aidx[m]);
      write_u32_le(cp + static_cast<u64>(ep + 1u) * 4ULL, aidx[2u + m]); ep = ep + 2u; } }
  ws->n_cert_aux = end_off; ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc;
  return nop_cpcp_push_step(ws, STEP_SUB_CC, concl, 0u, ws->u32_scr, 4u) &&
         nop_cpcp_add_base_cl(ws, cl_lits, clen) && nop_add_clause(ws, cl_lits, clen); }
bool nop_check_uf_model(NopWs *ws) {
  TermArena const *ar = ws->arena; u32 added = 0u;
  if (ws->sym_app_head == nullptr) { return false; }
  for (u32 sy = 0u; sy < ws->n_sym_map && added < 32u; sy = sy + 1u) {
    u32 head = ws->sym_app_head[sy];
    if (head == NOP_NONE || ws->app_next[head] == NOP_NONE) { continue; }
    for (u32 i = head; i != NOP_NONE && added < 32u; i = ws->app_next[i]) {
      NopAppRec const &a = ws->uf_apps[i];
      for (u32 j = ws->app_next[i]; j != NOP_NONE && added < 32u; j = ws->app_next[j]) {
        NopAppRec const &b = ws->uf_apps[j];
        if (a.n_args != b.n_args || ws->val_eid[a.tid] == ws->val_eid[b.tid]) { continue; }
        bool eq_args = true;
        for (u32 m = 0u; m < a.n_args; m = m + 1u) {
          if (ws->val_eid[ar->pool[a.arg_off + m]] != ws->val_eid[ar->pool[b.arg_off + m]]) {
            eq_args = false; break; } }
        if (!eq_args) { continue; }
        u32 ki = (i < j) ? i : j; u32 kj = (i < j) ? j : i;
        if (!nop_dedup_insert(ws, ki, kj, DEDUP_CC)) { continue; }
        if (!nop_ensure_conf_scr(ws, a.n_args + 2u)) { return true; }
        u32 clen = 0u;
        for (u32 m = 0u; m < a.n_args; m = m + 1u) {
          u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
          if (ua == ub) { continue; }
          i32 eql = nop_mk_eq_lit(ws, ua, ub);
          if (eql <= 0) { ws->err = 1u; return true; }
          ws->conf_scr[clen] = -eql; clen = clen + 1u; }
        i32 eqr = nop_mk_eq_lit(ws, a.tid, b.tid);
        if (eqr <= 0) { ws->err = 1u; return true; }
        ws->conf_scr[clen] = eqr; clen = clen + 1u;
        if (ws->unprov_sat_only != 0u) { nop_add_clause(ws, ws->conf_scr, clen); }
        else if (!nop_emit_cc_cong(ws, i, j, ws->conf_scr, clen)) { ws->err = 1u; return true; }
        added = added + 1u; } } }
  return added > 0u; }
static u32 nop_mk_select(NopWs *ws, u32 arr_tid, u32 idx_tid) {
  TermArena *ar = ws->arena; u32 asid = ar->nodes[arr_tid].sort_id;
  auto r = arena_mk_binary(*ar, NodeOp::ARRAY_SELECT, arr_tid, idx_tid, ar->sorts[asid].b);
  if (!r.is_ok()) { ws->err = 1u; return NOP_NONE; }
  u32 st = r.value_unchecked();
  if (!nop_translate_subdag(ws, st)) { return NOP_NONE; }
  return st; }
static bool nop_emit_arr_cl(NopWs *ws, u32 opc, i32 l0, i32 l1, u32 nl) {
  if (l0 == 0 || (nl > 1u && l1 == 0)) { ws->err = 1u; return false; }
  if (ws->n_arr_lemmas >= 32768u) { ws->sat_incomplete = 1u; return false; }
  ws->n_arr_lemmas = ws->n_arr_lemmas + 1u; ws->unit4[0] = l0; ws->unit4[1] = l1;
  if (ws->unprov_sat_only != 0u) { return nop_add_clause(ws, ws->unit4, nl); }
  u32 t0 = ws->bvars[lit_to_bv(l0)].tid; u32 d0 = (l0 > 0) ? t0 : nop_mk_not_tid(ws, t0);
  if (nl == 1u) { return nop_cpcp_emit_cl(ws, opc, d0, ws->unit4, 1u); }
  u32 t1 = ws->bvars[lit_to_bv(l1)].tid; u32 d1 = (l1 > 0) ? t1 : nop_mk_not_tid(ws, t1);
  return nop_cpcp_emit_cl(ws, opc, nop_mk_or2_tid(ws, d0, d1), ws->unit4, 2u); }
static u32 nop_walk_arr_sel(NopWs *ws, u32 a_tid, u32 j_tid) {
  u32 cur = a_tid;
  while (cur < ws->cap_ufp && ws->uf_parent[cur] != cur && ws->arr_added < 128u) {
    u32 peer = ws->uf_parent[cur]; i32 elit = ws->uf_edge_lit[cur];
    if (elit == 0 || peer == cur) { break; }
    u32 sc = nop_mk_select(ws, cur, j_tid); u32 sp = nop_mk_select(ws, peer, j_tid);
    if (sc == NOP_NONE || sp == NOP_NONE) { return NOP_NONE; }
    if (nop_dedup_insert(ws, (sc < sp) ? sc : sp, (sc < sp) ? sp : sc, DEDUP_CONG)) {
      i32 eqs = nop_mk_eq_lit(ws, sc, sp);
      if (eqs <= 0 || !nop_emit_arr_cl(ws, STEP_ARR_ROW1, -elit, eqs, 2u)) { return NOP_NONE; }
      ws->arr_added = ws->arr_added + 1u; }
    cur = peer; }
  return cur; }
bool nop_arr_check_model(NopWs *ws) {
  if (ws->n_sels == 0u && ws->n_stos == 0u && ws->n_cons == 0u && ws->n_eqs == 0u) {
    return false; }
  TermArena *ar = ws->arena; ws->arr_added = 0u;
  u32 snap_nn = ar->n_nodes; u32 snap_sel = ws->n_sels;
  u32 snap_con = ws->n_cons; u32 snap_sto = ws->n_stos; u32 snap_eq = ws->n_eqs;
  for (u32 wi = 0u; wi < snap_sto && ws->arr_added < 128u; wi = wi + 1u) {
    u32 st = ws->arr_stos[wi].sto_tid; u32 it = ws->arr_stos[wi].idx_tid;
    u32 vt = ws->arr_stos[wi].val_tid; u32 sw = nop_mk_select(ws, st, it);
    if (sw != NOP_NONE && nop_dedup_insert(ws, sw, vt, DEDUP_ROW1)) {
      i32 eqv = nop_mk_eq_lit(ws, sw, vt);
      if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
        ws->arr_added = ws->arr_added + 1u; } } }
  u32 snap_app = ws->n_apps;
  for (u32 i = 0u; i < snap_app && ws->arr_added < 128u; i = i + 1u) {
    for (u32 j = i + 1u; j < snap_app && ws->arr_added < 128u; j = j + 1u) {
      NopAppRec const &a = ws->uf_apps[i]; NopAppRec const &b = ws->uf_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args) { continue; }
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
        if (ua != ub && ar->sorts[ar->nodes[ua].sort_id].kind == 4u &&
            ws->val_eid[ua] != ws->val_eid[ub] &&
            nop_dedup_insert(ws, (ua < ub) ? ua : ub, (ua < ub) ? ub : ua, 9u)) {
          if (nop_mk_eq_lit(ws, ua, ub) > 0) { ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 si = 0u; si < ws->n_sels && ws->arr_added < 128u; si = si + 1u) {
    u32 sel_t = ws->arr_sels[si].sel_tid; u32 arr_t = ws->arr_sels[si].arr_tid;
    u32 j_t = ws->arr_sels[si].idx_tid;   u32 asort = ws->arr_sels[si].arr_sort;
    if (arr_t >= snap_nn || j_t >= snap_nn) { continue; }
    for (u32 ci = 0u; ci < snap_con && ws->arr_added < 128u; ci = ci + 1u) {
      if (ws->arr_cons[ci].arr_sort != asort ||
          ws->val_eid[arr_t] != ws->val_eid[ws->arr_cons[ci].con_tid]) { continue; }
      u32 ct = ws->arr_cons[ci].con_tid; u32 vt = ws->arr_cons[ci].val_tid;
      if (nop_walk_arr_sel(ws, arr_t, j_t) == NOP_NONE ||
          nop_walk_arr_sel(ws, ct, j_t) == NOP_NONE) { return true; }
      u32 sc = nop_mk_select(ws, ct, j_t);
      if (sc == NOP_NONE) { return true; }
      if ((sel_t >= snap_nn || sc >= snap_nn || ws->val_eid[sel_t] != ws->val_eid[vt]) &&
          nop_dedup_insert(ws, sc, vt, DEDUP_ROW1)) {
        i32 eqv = nop_mk_eq_lit(ws, sc, vt);
        if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
          ws->arr_added = ws->arr_added + 1u; } } }
    for (u32 wi = 0u; wi < snap_sto && ws->arr_added < 128u; wi = wi + 1u) {
      if (ws->arr_stos[wi].arr_sort != asort ||
          ws->val_eid[arr_t] != ws->val_eid[ws->arr_stos[wi].sto_tid]) { continue; }
      u32 st = ws->arr_stos[wi].sto_tid; u32 bt = ws->arr_stos[wi].base_tid;
      u32 it = ws->arr_stos[wi].idx_tid; u32 vt = ws->arr_stos[wi].val_tid;
      if (nop_walk_arr_sel(ws, arr_t, j_t) == NOP_NONE ||
          nop_walk_arr_sel(ws, st, j_t) == NOP_NONE) { return true; }
      u32 sw = nop_mk_select(ws, st, j_t);
      if (sw == NOP_NONE) { return true; }
      if (ws->val_eid[it] == ws->val_eid[j_t]) {
        if ((sel_t >= snap_nn || sw >= snap_nn || ws->val_eid[sel_t] != ws->val_eid[vt]) &&
            nop_dedup_insert(ws, sw, vt, DEDUP_ROW1)) {
          i32 eqv = nop_mk_eq_lit(ws, sw, vt);
          if (it == j_t) {
            if (eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, eqv, 0, 1u)) {
              ws->arr_added = ws->arr_added + 1u; }
          } else {
            i32 eqi = nop_mk_eq_lit(ws, it, j_t);
            if (eqi > 0 && eqv > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, -eqi, eqv, 2u)) {
              ws->arr_added = ws->arr_added + 1u; } } } } else {
        u32 sr = nop_mk_select(ws, bt, j_t);
        if (sr == NOP_NONE) { return true; }
        if ((sel_t >= snap_nn || sr >= snap_nn || sw >= snap_nn ||
             ws->val_eid[sel_t] != ws->val_eid[sr]) &&
            nop_dedup_insert(ws, sw, sr, DEDUP_ROW2)) {
          i32 eqi = nop_mk_eq_lit(ws, it, j_t); i32 eqr = nop_mk_eq_lit(ws, sw, sr);
          if (eqi > 0 && eqr > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW, eqi, eqr, 2u)) {
            ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 i = 0u; i < snap_sel && ws->arr_added < 128u; i = i + 1u) {
    for (u32 j = i + 1u; j < snap_sel && ws->arr_added < 128u; j = j + 1u) {
      NopSelRec const &s1 = ws->arr_sels[i]; NopSelRec const &s2 = ws->arr_sels[j];
      if (s1.arr_sort != s2.arr_sort || ws->val_eid[s1.arr_tid] != ws->val_eid[s2.arr_tid] ||
          ws->val_eid[s1.idx_tid] != ws->val_eid[s2.idx_tid] ||
          ws->val_eid[s1.sel_tid] == ws->val_eid[s2.sel_tid]) { continue; }
      u32 r = nop_walk_arr_sel(ws, s1.arr_tid, s1.idx_tid);
      if (r == NOP_NONE || nop_walk_arr_sel(ws, s2.arr_tid, s2.idx_tid) == NOP_NONE) {
        return true; }
      if (s1.idx_tid != s2.idx_tid) {
        u32 sr1 = nop_mk_select(ws, r, s1.idx_tid); u32 sr2 = nop_mk_select(ws, r, s2.idx_tid);
        if (sr1 == NOP_NONE || sr2 == NOP_NONE) { return true; }
        if (nop_dedup_insert(ws, (sr1 < sr2) ? sr1 : sr2, (sr1 < sr2) ? sr2 : sr1, DEDUP_CONG)) {
          i32 eqi = nop_mk_eq_lit(ws, s1.idx_tid, s2.idx_tid);
          i32 eqs = nop_mk_eq_lit(ws, sr1, sr2);
          if (eqi > 0 && eqs > 0 && nop_emit_arr_cl(ws, STEP_ARR_ROW1, -eqi, eqs, 2u)) {
            ws->arr_added = ws->arr_added + 1u; } } } } }
  for (u32 i = 0u; i < snap_eq && ws->arr_added < 128u; i = i + 1u) {
    if (ws->eq_recs[i].sort_kind != 4u || ws->assign[ws->eq_recs[i].bv] >= 0) { continue; }
    u32 a = ws->eq_recs[i].lhs_tid; u32 b = ws->eq_recs[i].rhs_tid;
    if (!nop_dedup_insert(ws, a, b, DEDUP_EXT)) { continue; }
    u32 asid = ar->nodes[a].sort_id;
    auto kr = arena_mk_binary(*ar, NodeOp::ARRAY_DEQ_DIFF, a, b, ar->sorts[asid].a);
    if (!kr.is_ok()) { ws->err = 1u; return true; }
    u32 kt = kr.value_unchecked();
    u32 sa = nop_mk_select(ws, a, kt); u32 sb = nop_mk_select(ws, b, kt);
    if (sa == NOP_NONE || sb == NOP_NONE) { return true; }
    i32 eqab = bv_pos_lit(ws->eq_recs[i].bv); i32 eqs = nop_mk_eq_lit(ws, sa, sb);
    if (eqs > 0 && nop_emit_arr_cl(ws, STEP_ARR_EXT, eqab, -eqs, 2u)) {
      ws->arr_added = ws->arr_added + 1u; } }
  return ws->arr_added > 0u; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_solver "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static inline void nop_bump_act(NopWs *ws, u32 bv) {
  ws->var_act[bv] = ws->var_act[bv] + ws->act_inc;
  if (ws->var_act[bv] > 0x40000000u) {
    for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->var_act[i] = ws->var_act[i] >> 1u; }
    ws->act_inc = (ws->act_inc >> 1u) | 1u; }
  if (ws->dec_pos[bv] != NOP_NONE) { nop_heap_sift_up(ws, ws->dec_pos[bv]); } }
static u32 nop_bcp_2wl(NopWs *ws) {
  ws->prop_conf_cl = NOP_NONE;
  if (ws->unsat_lvl0 != 0u) { return 3u; }
  while (ws->qhead < ws->trail_len) {
    i32 p = ws->trail[ws->qhead]; ws->qhead = ws->qhead + 1u;
    NopBVar const &b = ws->bvars[lit_to_bv(p)]; u32 hid = (p > 0) ? b.pos_hyp : b.neg_hyp;
    if (hid != NOP_NONE) {
      ws->t_dirty = 1u;
      if (sundance_lira_assert_hyp(ws->ctx_h, hid) == 0u) { return 1u; } }
    u32 fwl = lit_wl_idx(-p); u32 cur = ws->w_head[fwl]; u32 prev = NOP_NONE;
    while (cur != NOP_NONE) {
      u32 nxt = ws->w_next[cur]; u32 cid = cur >> 1u; u32 slot = cur & 1u;
      u32 off = ws->clauses[cid].off; u32 len = ws->clauses[cid].len;
      i32 other = ws->cl_lits[off + (slot ^ 1u)]; i8 oval = lit_val(ws, other);
      if (oval > 0) { prev = cur; cur = nxt; continue; }
      u32 rep = 0u;
      for (u32 k = 2u; k < len; k = k + 1u) {
        if (lit_val(ws, ws->cl_lits[off + k]) >= 0) { rep = k; break; } }
      if (rep != 0u) {
        if (prev == NOP_NONE) { ws->w_head[fwl] = nxt; } else { ws->w_next[prev] = nxt; }
        i32 nl = ws->cl_lits[off + rep];
        ws->cl_lits[off + rep] = ws->cl_lits[off + slot]; ws->cl_lits[off + slot] = nl;
        u32 wi = lit_wl_idx(nl); ws->w_next[cur] = ws->w_head[wi]; ws->w_head[wi] = cur;
        cur = nxt; continue; }
      prev = cur;
      if (oval < 0) { ws->prop_conf_cl = cid; return 2u; }
      nop_enqueue(ws, other, cid); cur = nxt; } }
  return 0u; }
static u32 nop_analyze(NopWs *ws, const i32 *init_lits, u32 n_init) {
  u32 max_lvl = 0u;
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    u32 vl = ws->var_lvl[lit_to_bv(init_lits[i])]; if (vl > max_lvl) { max_lvl = vl; } }
  if (n_init == 0u || max_lvl == 0u) { return 1u; }
  if (max_lvl < ws->cur_lvl) { nop_backtrack(ws, max_lvl); }
  u32 out_len = 1u; u32 path_c = 0u;
  for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->ana_seen[i] = 0u; }
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    i32 l = init_lits[i]; u32 bv = lit_to_bv(l);
    if (ws->ana_seen[bv] == 0u) {
      ws->ana_seen[bv] = 1u; nop_bump_act(ws, bv);
      if (ws->var_lvl[bv] == max_lvl) { path_c = path_c + 1u; } else if (ws->var_lvl[bv] > 0u) {
        if (!nop_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = l; out_len = out_len + 1u; } } }
  u32 idx = ws->trail_len; i32 uip = 0;
  while (idx > 0u) {
    idx = idx - 1u; i32 p = ws->trail[idx]; u32 pv = lit_to_bv(p);
    if (ws->ana_seen[pv] == 0u) { continue; }
    ws->ana_seen[pv] = 0u; path_c = path_c - 1u; u32 rcl = ws->reason[pv];
    if (path_c == 0u || rcl == NOP_NONE) { uip = -p; break; }
    u32 roff = ws->clauses[rcl].off; u32 rlen = ws->clauses[rcl].len;
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      i32 q = ws->cl_lits[roff + k]; u32 qv = lit_to_bv(q);
      if (qv == pv || ws->ana_seen[qv] != 0u || ws->var_lvl[qv] == 0u) { continue; }
      ws->ana_seen[qv] = 1u; nop_bump_act(ws, qv);
      if (ws->var_lvl[qv] == max_lvl) { path_c = path_c + 1u; } else {
        if (!nop_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = q; out_len = out_len + 1u; } } }
  if (uip == 0 || !nop_ensure_conf_scr(ws, 1u)) { return 2u; }
  ws->conf_scr[0] = uip; ws->act_inc = ws->act_inc + (ws->act_inc >> 4u) + 1u;
  ws->confl_rst = ws->confl_rst + 1u; return nop_add_clause(ws, ws->conf_scr, out_len) ? 0u : 2u;
}
static bool nop_record_bb_leaves(NopWs *ws, const i32 *cl_lits, const u32 *base_dt, u32 nc) {
  TermArena *ar = ws->arena;
  u32 n_fn = sundance_lira_get_bb_node(ws->ctx_h, 0u, ws->bb_info5, &ws->bb_mag_out);
  if (n_fn < 2u || n_fn > 1024u || !nop_ensure_aux_u32(ws, 5u * n_fn + 2u * nc + 416u)) {
    return false; }
  u32 *sp_pos = ws->aux_u32; u32 *sp_neg = sp_pos + n_fn; u32 *sp_bv = sp_neg + n_fn;
  u32 *sp_l = sp_bv + n_fn;  u32 *sp_r = sp_l + n_fn;     u32 *dfs_n = sp_r + n_fn;
  u32 *dfs_p = dfs_n + 66u;  u32 *pth_n = dfs_p + 66u;    u32 *pth_d = pth_n + 66u;
  u32 *l_dt = pth_d + 66u;   i32 *l_cl = reinterpret_cast<i32 *>(l_dt + nc + 68u);
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (sundance_lira_get_bb_node(ws->ctx_h, i, ws->bb_info5, &ws->bb_mag_out) != n_fn) {
      return false; }
    if (ws->bb_info5[0] == 0u) { sp_l[i] = NOP_NONE; sp_r[i] = NOP_NONE; continue; }
    u32 vtid = ws->bb_info5[1]; u64 mag = ws->bb_mag_out;
    if (vtid >= ar->n_nodes || ws->bb_info5[2] >= i || ws->bb_info5[3] >= i ||
        ar->nodes[vtid].sort_id != ar->sid_int) { return false; }
    auto kr = arena_mk_int_u64(*ar, mag, (ws->bb_info5[4] != 0u) && (mag != 0ULL));
    if (!kr.is_ok()) { return false; }
    auto lr = arena_mk_binary(*ar, NodeOp::INT_LE, vtid, kr.value_unchecked(), ar->sid_bool);
    if (!lr.is_ok()) { return false; }
    u32 atid = lr.value_unchecked(); u32 ntid = nop_mk_not_tid(ws, atid);
    u32 bv = nop_new_bvar(ws, atid, NOP_NONE, NOP_NONE, BV_PURE);
    if (ntid == NOP_NONE || bv == NOP_NONE) { return false; }
    sp_pos[i] = atid; sp_neg[i] = ntid; sp_bv[i] = bv;
    sp_l[i] = ws->bb_info5[2]; sp_r[i] = ws->bb_info5[3]; }
  dfs_n[0] = n_fn - 1u; dfs_p[0] = 0u; u32 sp = 1u; u32 depth = 0u;
  while (sp > 0u) {
    u32 idx = dfs_n[sp - 1u]; u32 ph = dfs_p[sp - 1u];
    if (sp_l[idx] == NOP_NONE) {
      if (depth == 0u) { return false; }
      for (u32 j = 0u; j < nc; j = j + 1u) { l_dt[j] = base_dt[j]; l_cl[j] = cl_lits[j]; }
      for (u32 d = 0u; d < depth; d = d + 1u) {
        u32 sn = pth_n[d]; u32 sd = pth_d[d]; l_dt[nc + d] = (sd == 0u) ? sp_neg[sn] : sp_pos[sn];
        l_cl[nc + d] = (sd == 0u) ? bv_neg_lit(sp_bv[sn]) : bv_pos_lit(sp_bv[sn]); }
      u32 tcl = nc + depth;
      u32 lc = (tcl == 1u) ? l_dt[0] : ((tcl == 2u) ? nop_mk_or2_tid(ws, l_dt[0], l_dt[1])
                                                    : NOP_NONE);
      if (tcl > 2u) {
        auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(l_dt, tcl), ar->sid_bool);
        if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
          lc = pr.value_unchecked(); } }
      if (lc == NOP_NONE) { return false; }
      u32 need_aux = ws->n_cert_aux + 65536u;
      if (need_aux > ws->cap_cert_aux) {
        u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                                &ws->cap_cert_aux, need_aux, 1ULL);
        if (np == 0ULL) { return false; }
        ws->cert_aux = reinterpret_cast<u8 *>(np); }
      ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
      ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 0u;
      ws->step_req.arith_sort = 1u; ws->step_req.n_prob_lits = ar->n_lits;
      u64 w = sundance_lira_emit_bb_leaf_aux(ws->ctx_h, idx, ws->cert_aux + ws->n_cert_aux,
                                             static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                             &ws->step_req, ws->step_meta6);
      if (w == 0ULL) { return false; }
      ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
      if (!nop_cpcp_push_step(ws, ws->step_meta6[0], lc, 0u, &ws->step_meta6[2], ws->step_meta6[1])
          || !nop_cpcp_add_base_cl(ws, l_cl, tcl)) { return false; }
      sp = sp - 1u; } else if (ph == 0u) {
      if (depth >= 64u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 1u; pth_n[depth] = idx; pth_d[depth] = 0u; depth = depth + 1u;
      dfs_n[sp] = sp_l[idx]; dfs_p[sp] = 0u; sp = sp + 1u; } else if (ph == 1u) {
      if (depth == 0u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 2u; pth_n[depth - 1u] = idx; pth_d[depth - 1u] = 1u;
      dfs_n[sp] = sp_r[idx]; dfs_p[sp] = 0u; sp = sp + 1u;
    } else { depth = depth - 1u; sp = sp - 1u; } }
  return true; }
static bool nop_record_lira_conflict(NopWs *ws, const i32 *cl_lits, u32 nc) {
  if (ws->unprov_sat_only != 0u) { return true; }
  TermArena *ar = ws->arena;
  u32 n_mags = sundance_lira_get_bb_split_mags(ws->ctx_h, ws->bb_mags_scr, 128u);
  if (n_mags > 128u) { return false; }
  for (u32 i = 0u; i < n_mags; i = i + 1u) {
    u64 m = ws->bb_mags_scr[i]; bool found = false;
    for (u32 j = 0u; j < ar->n_lits; j = j + 1u) { if (ar->lits[j] == m) { found = true; break; } }
    if (!found) {
      u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ar->lits),
                              &ar->cap_lits, ar->n_lits + 1u, 8ULL);
      if (np == 0ULL) { return false; }
      ar->lits = reinterpret_cast<u64 *>(np);
      ar->lits[ar->n_lits] = m; ar->n_lits = ar->n_lits + 1u;
    } }
  u32 concl = NOP_NONE; u32 asort = 2u;
  if (!nop_ensure_conf_scr(ws, nc + 2u)) { return false; }
  u32 *dtids = reinterpret_cast<u32 *>(ws->conf_scr);
  if (nc == 0u) { concl = ar->tid_false; } else {
    for (u32 i = 0u; i < nc; i = i + 1u) {
      i32 l = cl_lits[i]; u32 atid = ws->bvars[lit_to_bv(l)].tid;
      if (atid == NOP_NONE || nop_nch(ar, atid) != 2u) { return false; }
      u32 cs = (ar->nodes[nop_ch(ar, atid, 0u)].sort_id == ar->sid_real) ? 1u : 0u;
      if (asort == 2u) { asort = cs; } else if (asort != cs) { asort = 1u; }
      dtids[i] = (l > 0) ? atid : nop_mk_not_tid(ws, atid);
      if (dtids[i] == NOP_NONE) { return false; } }
    if (nc == 1u) { concl = dtids[0]; }
    else if (nc == 2u) { concl = nop_mk_or2_tid(ws, dtids[0], dtids[1]); } else {
      auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, nc), ar->sid_bool);
      if (pr.is_ok() && nop_ensure_tid_cap(ws, pr.value_unchecked() + 1u)) {
        concl = pr.value_unchecked(); } } }
  if (concl == NOP_NONE) { return false; }
  u32 need_aux = ws->n_cert_aux + 65536u;
  if (need_aux > ws->cap_cert_aux) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                            &ws->cap_cert_aux, need_aux, 1ULL);
    if (np == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(np); }
  ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
  ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 1u;
  ws->step_req.arith_sort = asort; ws->step_req.n_prob_lits = ar->n_lits;
  u64 w = sundance_lira_emit_step_aux(ws->ctx_h, ws->cert_aux + ws->n_cert_aux,
                                      static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                      &ws->step_req, ws->step_meta6);
  if (w == 0ULL) { return nop_record_bb_leaves(ws, cl_lits, dtids, nc); }
  ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
  if (!nop_cpcp_push_step(ws, ws->step_meta6[0], concl, 0u,
                          &ws->step_meta6[2], ws->step_meta6[1])) { return false; }
  if (nc == 0u && ws->saw_top_false == 0u) {
    ws->saw_top_false = 1u; ws->top_false_steps = ws->n_cpcp_steps;
    ws->top_false_words = ws->n_step_words; }
  return (nc == 0u) ? true : nop_cpcp_add_base_cl(ws, cl_lits, nc); }
static u32 nop_learn_lira_conflict(NopWs *ws) {
  if (!nop_ensure_conf_scr(ws, 1024u)) { return 2u; }
  u32 nc = sundance_lira_extract_conflict_lits(ws->ctx_h, ws->conf_scr, ws->cap_conf_scr);
  if (nc == 0u && ws->cur_lvl != 0u) { return 2u; }
  if (nc > ws->cap_dfs_scr) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                           &ws->cap_dfs_scr, nc + 4u, 4ULL);
    if (p == 0ULL) { return 2u; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  i32 *cp = reinterpret_cast<i32 *>(ws->dfs_scr);
  for (u32 i = 0u; i < nc; i = i + 1u) { cp[i] = ws->conf_scr[i]; }
  if (!nop_record_lira_conflict(ws, cp, nc)) { ws->unprov_sat_only = 1u; }
  return (ws->cur_lvl == 0u) ? 1u : nop_analyze(ws, cp, nc); }
u64 nop_solve(NopWs *ws) {
  ws->t_dirty = 1u;
  for (u32 loops = 0u; loops < ws->max_loops; loops = loops + 1u) {
    if (!nop_ensure_sat_cap(ws) || ws->err != 0u) { return NOP_UNKNOWN; }
    u32 pr = nop_bcp_2wl(ws);
    if (pr != 0u) {
      if (pr == 3u) { return (ws->unprov_sat_only == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
      u32 res = 2u;
      if (pr == 1u) {
        if (sundance_lira_check_lira(ws->ctx_h) != NOP_UNSAT) { return NOP_UNKNOWN; }
        res = nop_learn_lira_conflict(ws); } else {
        u32 ci = ws->prop_conf_cl;
        if (ci >= ws->n_clauses) { return NOP_UNKNOWN; }
        res = nop_analyze(ws, ws->cl_lits + ws->clauses[ci].off, ws->clauses[ci].len); }
      if (res == 1u || ws->unsat_lvl0 != 0u) {
        return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
      if (res == 2u) { return NOP_UNKNOWN; }
      continue; }
    if (ws->cur_lvl == 0u && ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc0 = sundance_lira_check_lira(ws->ctx_h);
      if (rc0 == NOP_UNKNOWN) { return NOP_UNKNOWN; }
      if (rc0 == NOP_UNSAT) {
        nop_learn_lira_conflict(ws);
        return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; } }
    if (ws->confl_rst >= ws->rst_lim && ws->cur_lvl > 0u) {
      nop_backtrack(ws, 0u); ws->confl_rst = 0u;
      ws->rst_lim = ws->rst_lim + (ws->rst_lim >> 2u) + 64u; }
    u32 pick = NOP_NONE;
    while (ws->heap_sz > 0u) {
      u32 cand = nop_heap_pop(ws);
      if (ws->assign[cand] == 0) { pick = cand; break; } }
    if (pick != NOP_NONE) {
      if (sundance_lira_push(ws->ctx_h) == 0u) { return NOP_UNKNOWN; }
      ws->cur_lvl = ws->cur_lvl + 1u; ws->lvl_head[ws->cur_lvl] = ws->trail_len;
      i32 dlit = (ws->saved_phase[pick] > 0) ? bv_pos_lit(pick) : bv_neg_lit(pick);
      nop_enqueue(ws, dlit, NOP_NONE); continue; }
    if (ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc = sundance_lira_check_lira(ws->ctx_h);
      if (rc == NOP_UNKNOWN) { return NOP_UNKNOWN; }
      if (rc == NOP_UNSAT) {
        u32 res = nop_learn_lira_conflict(ws);
        if (res == 1u || ws->unsat_lvl0 != 0u) {
          return (ws->unprov_sat_only == 0u && ws->err == 0u) ? NOP_UNSAT : NOP_UNKNOWN; }
        if (res == 2u) { return NOP_UNKNOWN; }
        continue; } }
    if (!nop_build_model_eids(ws)) { return NOP_UNKNOWN; }
    ws->need_sat_wit = 0u;
    bool c_neq = nop_check_neq_model(ws); bool c_dst = nop_check_dist_model(ws);
    bool c_uf  = nop_check_uf_model(ws);  bool c_arr = nop_arr_check_model(ws);
    bool c_dt  = nop_check_dt_model(ws, false);
    if (c_neq || c_dst || c_uf || c_arr || c_dt) {
      if (ws->err != 0u) { return NOP_UNKNOWN; }
      continue; }
    if (ws->inst_rounds < 64u && ws->total_insts < 4096u) {
      if (nop_instantiate_round(ws, 256u)) {
        if (ws->err != 0u) { return NOP_UNKNOWN; }
        continue; }
    } else { ws->sat_incomplete = 1u; }
    if (ws->n_dt_sorts > 0u && nop_check_dt_model(ws, true)) {
      if (ws->err != 0u) { return NOP_UNKNOWN; }
      continue; }
    if (ws->need_sat_wit != 0u && ws->unprov_sat_only == 0u) {
      ws->unprov_sat_only = 1u;
      if (ws->cur_lvl > 0u) { nop_backtrack(ws, 0u); }
      continue; }
    return (ws->sat_incomplete == 0u && ws->err == 0u) ? NOP_SAT : NOP_UNKNOWN; }
  return NOP_UNKNOWN; }
} // namespace sundance::nop
"

cpp0_decl! (wf := true, prune_inline := true) nop_entry "
#include \"sundance_nop_combine.hpp\"
namespace sundance::nop {
static u64 nop_write_kind5(NopWs *ws, u32 eid, const BigRat *val, u8 *dst, u64 cap) {
  if (ws->cap_limb_scr < 512u) {
    u64 np = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr), &ws->cap_limb_scr, 512u, 8ULL);
    if (np == 0ULL) { return 0ULL; }
    ws->limb_scr = reinterpret_cast<u64 *>(np); }
  if (val->num == BI_ZERO) {
    if (cap < 24ULL) { return 0ULL; }
    write_u32_le(dst + 0ULL, eid); write_u32_le(dst + 4ULL, 5u);
    write_u32_le(dst + 8ULL, 0u);  write_u32_le(dst + 12ULL, 1u);
    write_u64_le(dst + 16ULL, 1ULL); return 24ULL; }
  if (sundance_lira_unpack_rat_limbs(ws->ctx_h, val, ws->limb_scr,
                                     ws->limb_scr + 256u, 256u, ws->rat_meta3) == 0u) {
    return 0ULL; }
  u32 neg = ws->rat_meta3[0]; u32 nn = ws->rat_meta3[1]; u32 dn = ws->rat_meta3[2];
  u64 need = 16ULL + static_cast<u64>(nn + dn) * 8ULL;
  if (dn == 0u || need > cap) { return 0ULL; }
  write_u32_le(dst + 0ULL, eid); write_u32_le(dst + 4ULL, 5u);
  write_u32_le(dst + 8ULL, nn | (neg != 0u ? 0x80000000u : 0u)); write_u32_le(dst + 12ULL, dn);
  u64 off = 16ULL;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    write_u64_le(dst + off, ws->limb_scr[i]); off = off + 8ULL; }
  for (u32 i = 0u; i < dn; i = i + 1u) {
    write_u64_le(dst + off, ws->limb_scr[256u + i]); off = off + 8ULL; }
  return off; }
static u64 nop_build_arr_pairs(NopWs *ws, u32 rep_root, u32 arr_sort) {
  TermArena const *ar = ws->arena; u32 isk = ar->sorts[ar->sorts[arr_sort].a].kind;
  u32 esk = ar->sorts[ar->sorts[arr_sort].b].kind; u32 max_d = ws->n_stos + 16u;
  if (isk == 4u || esk == 4u || !nop_ensure_aux_u32(ws, 8192u)) { return NOP_NONE; }
  if (max_d > ws->cap_dfs_scr) {
    u64 p = nop_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, max_d, 4ULL);
    if (p == 0ULL) { return NOP_NONE; }
    ws->dfs_scr = reinterpret_cast<u32 *>(p); }
  u32 depth = 0u; u32 cur = rep_root;
  while (depth < max_d) {
    ws->dfs_scr[depth] = cur; depth = depth + 1u; u32 next_r = NOP_NONE;
    for (u32 wi = 0u; wi < ws->n_stos; wi = wi + 1u) {
      if (ws->arr_stos[wi].arr_sort == arr_sort &&
          nop_uf_root(ws, ws->arr_stos[wi].sto_tid) == cur) {
        u32 br = nop_uf_root(ws, ws->arr_stos[wi].base_tid); bool cyc = (br == cur);
        for (u32 d = 0u; d < depth && !cyc; d = d + 1u) {
          if (ws->dfs_scr[d] == br) { cyc = true; } }
        if (!cyc) { next_r = br; break; } } }
    if (next_r == NOP_NONE) { break; }
    cur = next_r; }
  u32 base_r = ws->dfs_scr[depth - 1u];
  u32 def_v = (esk == 0u) ? 0u : ((esk == 5u || esk == 9u) ? 0x10000000u : 1u);
  for (u32 ci = 0u; ci < ws->n_cons; ci = ci + 1u) {
    if (ws->arr_cons[ci].arr_sort == arr_sort &&
        nop_uf_root(ws, ws->arr_cons[ci].con_tid) == base_r) {
      def_v = ws->val_eid[ws->arr_cons[ci].val_tid]; break; } }
  ws->arr_def_out = def_v; u32 np = 0u; u32 *pairs = ws->aux_u32;
  for (u32 step = depth; step > 0u; step = step - 1u) {
    u32 cr = ws->dfs_scr[step - 1u];
    if (step < depth) {
      u32 pr = ws->dfs_scr[step];
      for (u32 wi = 0u; wi < ws->n_stos; wi = wi + 1u) {
        if (ws->arr_stos[wi].arr_sort == arr_sort &&
            nop_uf_root(ws, ws->arr_stos[wi].sto_tid) == cr &&
            nop_uf_root(ws, ws->arr_stos[wi].base_tid) == pr) {
          u32 iv = ws->val_eid[ws->arr_stos[wi].idx_tid];
          u32 ev = ws->val_eid[ws->arr_stos[wi].val_tid]; u32 pos = np;
          for (u32 k = 0u; k < np; k = k + 1u) { if (pairs[k * 2u] == iv) { pos = k; break; } }
          if (pos == np && np < 4096u) { np = np + 1u; }
          if (pos < 4096u) { pairs[pos * 2u] = iv; pairs[pos * 2u + 1u] = ev; }
          break; } } }
    for (u32 si = 0u; si < ws->n_sels; si = si + 1u) {
      if (ws->arr_sels[si].arr_sort == arr_sort &&
          nop_uf_root(ws, ws->arr_sels[si].arr_tid) == cr) {
        u32 iv = ws->val_eid[ws->arr_sels[si].idx_tid];
        u32 ev = ws->val_eid[ws->arr_sels[si].sel_tid]; u32 pos = np;
        for (u32 k = 0u; k < np; k = k + 1u) { if (pairs[k * 2u] == iv) { pos = k; break; } }
        if (pos == np && np < 4096u) { np = np + 1u; }
        if (pos < 4096u) { pairs[pos * 2u] = iv; pairs[pos * 2u + 1u] = ev; } } } }
  return np; }
u64 nop_emit_ufmd_model(NopWs *ws, u8 *dst, u64 cap) {
  if (cap < 32ULL || !nop_build_model_eids(ws)) { return 0ULL; }
  TermArena const *ar = ws->arena; bool is_dt = (ar->n_dt > 0u);
  u64 pos = is_dt ? nop_emit_dtmd_header(ws, dst, cap) : 16ULL;
  if (pos == 0ULL) { return 0ULL; }
  u32 n_ent = 0u;
  ws->br2.num = BI_ZERO; ws->br2.den = BI_ONE;
  for (u32 k = 0u; k < ws->n_rats; k = k + 1u) {
    ws->br0.num = ws->rat_nums[k]; ws->br0.den = ws->rat_dens[k];
    u64 w = nop_write_kind5(ws, ws->rat_eids[k], &ws->br0, dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos = pos + w; n_ent = n_ent + 1u;
    if (br_cmp(ws->pool, &ws->br0, &ws->br2) < 0) { br_copy(&ws->br2, &ws->br0); } }
  u64 fl = br_floor(ws->pool, &ws->br2); u64 step_neg = bi_from_i64(ws->pool, -1024LL);
  u64 cur_f = (fl != BI_OOM && step_neg != BI_OOM) ? bi_add(ws->pool, fl, step_neg) : BI_OOM;
  for (u32 f = 0u; f < 4u && cur_f != BI_OOM; f = f + 1u) {
    ws->br0.num = cur_f; ws->br0.den = BI_ONE;
    u64 w = nop_write_kind5(ws, 0x70000000u + f, &ws->br0, dst + pos, cap - pos);
    if (w == 0ULL) { return 0ULL; }
    pos = pos + w; n_ent = n_ent + 1u; cur_f = bi_add(ws->pool, cur_f, ws->rat_neg1.num); }
  for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
    if (ws->tr_done[t] == 0u || ar->nodes[t].sort_id == ar->sid_bool) { continue; }
    if (pos + 16ULL > cap) { return 0ULL; }
    write_u32_le(dst + pos + 0ULL, t); write_u32_le(dst + pos + 4ULL, 4u);
    write_u32_le(dst + pos + 8ULL, ws->val_eid[t]);
    write_u32_le(dst + pos + 12ULL, ar->nodes[t].sort_id); pos = pos + 16ULL; n_ent = n_ent + 1u;
  }
  for (u32 s = 0u; s < ws->n_sym_map; s = s + 1u) {
    SymRec const &sy = ar->syms[s]; SymKind syk = sym_kind(sy);
    if (syk != SymKind::FUN && syk != SymKind::SEL) { continue; }
    u32 sa = sym_arity(sy); u32 rsk = ar->sorts[sy.ret_sort].kind;
    if (sa == 0u && syk == SymKind::FUN) {
      if (rsk == 4u) {
        u32 rep = 0u;
        for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
          if (node_op(ar->nodes[t]) == NodeOp::SYM_REF && ar->nodes[t].a0 == s &&
              ws->tr_done[t] != 0u) { rep = nop_uf_root(ws, t); break; } }
        u64 np = nop_build_arr_pairs(ws, rep, sy.ret_sort);
        if (np == NOP_NONE || pos + 16ULL + np * 8ULL > cap) { return 0ULL; }
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 3u);
        write_u32_le(dst + pos + 8ULL, static_cast<u32>(np));
        write_u32_le(dst + pos + 12ULL, ws->arr_def_out); pos = pos + 16ULL;
        for (u32 k = 0u; k < static_cast<u32>(np); k = k + 1u) {
          write_u32_le(dst + pos, ws->aux_u32[k * 2u]);
          write_u32_le(dst + pos + 4ULL, ws->aux_u32[k * 2u + 1u]); pos = pos + 8ULL; }
      } else if (rsk == 0u) {
        if (pos + 16ULL > cap) { return 0ULL; }
        u32 bv = ws->sym_to_bvar[s]; u32 bval = (bv != NOP_NONE && ws->assign[bv] > 0) ? 1u : 0u;
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 0u);
        write_u32_le(dst + pos + 8ULL, bval); write_u32_le(dst + pos + 12ULL, 0u);
        pos = pos + 16ULL; } else {
        if (pos + 16ULL > cap) { return 0ULL; }
        u32 eid = (rsk == 5u || rsk == 9u) ? 0x10000000u : 1u;
        for (u32 t = 0u; t < ws->orig_nn; t = t + 1u) {
          if (node_op(ar->nodes[t]) == NodeOp::SYM_REF && ar->nodes[t].a0 == s &&
              ws->tr_done[t] != 0u) { eid = ws->val_eid[t]; break; } }
        write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 1u);
        write_u32_le(dst + pos + 8ULL, eid); write_u32_le(dst + pos + 12ULL, sy.ret_sort);
        pos = pos + 16ULL; }
      n_ent = n_ent + 1u; } else if (sa > 0u) {
      u32 max_r = 0u;
      for (u32 i = 0u; i < ws->n_apps; i = i + 1u) {
        if (ws->uf_apps[i].sym_id == s && ws->uf_apps[i].n_args == sa) { max_r = max_r + 1u; } }
      if (max_r == 0u || !nop_ensure_aux_u32(ws, max_r * (sa + 1u) + 8u)) { continue; }
      u32 nrows = 0u;
      for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
        for (u32 i = 0u; i < ws->n_apps; i = i + 1u) {
          NopAppRec const &ap = ws->uf_apps[i];
          if (ap.sym_id != s || ap.n_args != sa) { continue; }
          u32 rv = ws->val_eid[ap.tid];
          if ((pass == 0u && rv != 0u) || (pass == 1u && rv == 0u)) { continue; }
          bool dup = false;
          for (u32 r = 0u; r < nrows; r = r + 1u) {
            bool same = true;
            for (u32 c = 0u; c < sa; c = c + 1u) {
              if (ws->aux_u32[r * (sa + 1u) + c] != ws->val_eid[ar->pool[ap.arg_off + c]]) {
                same = false; break; } }
            if (same) { dup = true; break; } }
          if (dup) { continue; }
          for (u32 c = 0u; c < sa; c = c + 1u) {
            ws->aux_u32[nrows * (sa + 1u) + c] = ws->val_eid[ar->pool[ap.arg_off + c]]; }
          ws->aux_u32[nrows * (sa + 1u) + sa] = rv; nrows = nrows + 1u; } }
      if (nrows == 0u || nrows > 0xFFFFu) { continue; }
      u64 rwords = static_cast<u64>(nrows) * static_cast<u64>(sa + 1u);
      u64 abytes = align8_u64(rwords * 4ULL);
      if (pos + 16ULL + abytes > cap) { return 0ULL; }
      write_u32_le(dst + pos + 0ULL, s); write_u32_le(dst + pos + 4ULL, 2u);
      write_u32_le(dst + pos + 8ULL, sa | (nrows << 16u));
      write_u32_le(dst + pos + 12ULL, sy.ret_sort); pos = pos + 16ULL;
      for (u64 z = 0ULL; z < abytes; z = z + 1ULL) { dst[pos + z] = 0u; }
      for (u64 w = 0ULL; w < rwords; w = w + 1ULL) {
        write_u32_le(dst + pos + w * 4ULL, ws->aux_u32[w]); }
      pos = pos + abytes; n_ent = n_ent + 1u; } }
  u64 tot = align8_u64(pos);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  write_u32_le(dst + 0ULL, is_dt ? 0x444D5444u : 0x444D4655u); write_u32_le(dst + 4ULL, 1u);
  write_u32_le(dst + 8ULL, n_ent); write_u32_le(dst + 12ULL, static_cast<u32>(tot));
  return tot; }
static void nop_load_fe_patterns(TermArena *ar, const u8 *fe_ptr, u64 fe_len, u32 aoff) {
  if (aoff == 0u || static_cast<u64>(aoff) + 16ULL > fe_len) { return; }
  const u8 *ap = fe_ptr + aoff; u32 np = read_u32_le(ap + 0ULL); u32 npp = read_u32_le(ap + 4ULL);
  u64 p_end = 16ULL + static_cast<u64>(np) * 16ULL + align8_u64(static_cast<u64>(npp) * 4ULL);
  if (np == 0u || static_cast<u64>(aoff) + p_end > fe_len) { return; }
  const u32 *pool_src = reinterpret_cast<const u32 *>(ap + 16ULL + static_cast<u64>(np) * 16ULL);
  for (u32 i = 0u; i < np; i = i + 1u) {
    u64 eo = 16ULL + static_cast<u64>(i) * 16ULL;
    u32 qtid = read_u32_le(ap + eo + 0ULL); u32 btid = read_u32_le(ap + eo + 4ULL);
    u32 cnt  = read_u32_le(ap + eo + 8ULL); u32 poff = read_u32_le(ap + eo + 12ULL);
    if (cnt > 0u && cnt <= 4u && poff + cnt <= npp && btid < ar->n_nodes) {
      u32 mark = ar->n_patterns;
      if (arena_add_pattern(*ar, btid, span<const u32>(pool_src + poff, cnt)).is_ok() &&
          qtid < ar->n_nodes) { arena_stamp_quant_patterns(*ar, mark, btid, qtid); } } } }
extern \"C\" u64 sundance_nop_solve_fe_bytes(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                             u8 *out_ptr, u64 out_cap,
                                             u8 *work_ptr, u64 work_cap) {
  u64 fe_len = fe_len_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(fe_len_and_fuel >> 32ULL);
  if (fe_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr ||
      fe_len < 168ULL || out_cap < 128ULL || work_cap < 262144ULL) { return NOP_UNKNOWN; }
  if (read_u32_le(fe_ptr + 0ULL) != 1u) { return NOP_UNKNOWN; }
  u32 poff = read_u32_le(fe_ptr + 48ULL); u32 plen = read_u32_le(fe_ptr + 52ULL);
  u32 aoff = read_u32_le(fe_ptr + 100ULL);
  if (plen < 64u || static_cast<u64>(poff) + static_cast<u64>(plen) > fe_len) {
    return NOP_UNKNOWN; }
  u64 waddr = align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 262144ULL) { return NOP_UNKNOWN; }
  u64 hcap = work_cap - pad;
  u64 arena_cap = (hcap / 2ULL) & ~4095ULL; u64 lira_cap = hcap - arena_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(waddr);
  if (sd_bump_init(bump, waddr + 64ULL, arena_cap - 64ULL) == 0u) { return NOP_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  NopWs *ws = reinterpret_cast<NopWs *>(sd_bump_zalloc(bump, sizeof(NopWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok() ||
      !load_prob_bytes(*ar, fe_ptr + poff, static_cast<u64>(plen)).is_ok()) {
    return NOP_UNKNOWN; }
  nop_load_fe_patterns(ar, fe_ptr, fe_len, aoff); ws->arena = ar; ws->heap = bump->heap;
  ws->orig_nn = ar->n_nodes; ws->orig_na = ar->n_asserts; ws->n_sym_map = ar->n_syms;
  u32 nsy_a = (ar->n_syms > 0u) ? ar->n_syms : 1u;
  ws->sym_to_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_to_ctor = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_to_sel_ctor = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_to_sel_fidx = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  ws->sym_app_head = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nsy_a * 4ULL, 8ULL));
  if (ws->sym_to_bvar == nullptr || ws->sym_to_lvar == nullptr || ws->sym_to_ctor == nullptr ||
      ws->sym_to_sel_ctor == nullptr || ws->sym_to_sel_fidx == nullptr ||
      ws->sym_app_head == nullptr) { return NOP_UNKNOWN; }
  for (u32 i = 0u; i < nsy_a; i = i + 1u) {
    ws->sym_to_bvar[i] = NOP_NONE; ws->sym_to_lvar[i] = NOP_NONE;
    ws->sym_to_ctor[i] = NOP_NONE; ws->sym_to_sel_ctor[i] = NOP_NONE;
    ws->sym_to_sel_fidx[i] = NOP_NONE; ws->sym_app_head[i] = NOP_NONE; }
  if (!nop_can_support_arena(ws) || !nop_load_dt_table(ws)) { return NOP_UNKNOWN; }
  auto fr0 = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
  auto tr0 = arena_mk_const0(*ar, NodeOp::BOOL_TRUE, ar->sid_bool);
  if (!fr0.is_ok() || !tr0.is_ok()) { return NOP_UNKNOWN; }
  ar->tid_false = fr0.value_unchecked(); ar->tid_true = tr0.value_unchecked();
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(waddr + arena_cap), lira_cap,
                                    64u, 4096u, 8192u);
  if (ctx_h == 0ULL) { return NOP_UNKNOWN; }
  sundance_lira_enable_cutsat(ctx_h, 1u);
  ws->ctx_h = ctx_h; ws->pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(ctx_h));
  if (ws->pool == nullptr) { return NOP_UNKNOWN; }
  ws->rat_zero.num = BI_ZERO; ws->rat_zero.den = BI_ONE;
  ws->rat_one.num  = BI_ONE;  ws->rat_one.den  = BI_ONE;
  ws->rat_neg1.num = bi_from_i64(ws->pool, -1LL); ws->rat_neg1.den = BI_ONE;
  ws->act_inc = 1024u; ws->rst_lim = 256u;
  ws->max_loops = (fuel32 != 0u && fuel32 < 524288u) ? fuel32 : 524288u;
  if (!nop_translate_initial(ws)) { return NOP_UNKNOWN; }
  u64 verdict = nop_solve(ws);
  if (verdict != NOP_SAT && verdict != NOP_UNSAT) { return NOP_UNKNOWN; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_ptr[i] = 0u; }
  u64 out_plen = 0ULL;
  if (verdict == NOP_SAT) {
    if (32ULL + static_cast<u64>(plen) >= out_cap) { return NOP_UNKNOWN; }
    for (u32 i = 0u; i < plen; i = i + 1u) { out_ptr[32u + i] = fe_ptr[poff + i]; }
    out_plen = static_cast<u64>(plen); } else {
    arena_mark_prob_end(*ar);
    auto pr = arena_serialize_prob(*ar, out_ptr + 32ULL, out_cap - 32ULL);
    if (!pr.is_ok()) { return NOP_UNKNOWN; }
    out_plen = pr.value_unchecked(); }
  u64 pay_off = align8_u64(32ULL + out_plen);
  if (pay_off >= out_cap) { return NOP_UNKNOWN; }
  for (u64 z = 32ULL + out_plen; z < pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  u8 *pay = out_ptr + pay_off; u64 pay_cap = out_cap - pay_off;
  if (verdict == NOP_SAT) {
    u64 mlen = nop_emit_ufmd_model(ws, pay, pay_cap);
    if (mlen == 0ULL) { return NOP_UNKNOWN; }
    write_u32_le(out_ptr + 0ULL, 0x52504353u); write_u32_le(out_ptr + 4ULL, 10u);
    write_u32_le(out_ptr + 8ULL, 32u); write_u32_le(out_ptr + 12ULL, static_cast<u32>(out_plen));
    write_u32_le(out_ptr + 16ULL, static_cast<u32>(pay_off));
    write_u32_le(out_ptr + 20ULL, static_cast<u32>(mlen)); return NOP_SAT; }
  u64 clen = 0ULL; u32 nst_out = ws->n_cpcp_steps;
  if (ws->saw_top_false != 0u) {
    u32 ns_f = ws->top_false_steps; u32 nw_f = ws->top_false_words; nst_out = ns_f;
    u64 c_ax = align8_u64(64ULL + static_cast<u64>(nw_f) * 4ULL);
    clen = align8_u64(c_ax + static_cast<u64>(ws->n_cert_aux));
    if (clen > pay_cap) { return NOP_UNKNOWN; }
    for (u64 z = 0ULL; z < clen; z = z + 1ULL) { pay[z] = 0u; }
    write_u32_le(pay + 0ULL, 0x50435043u); write_u32_le(pay + 4ULL, 1u);
    write_u32_le(pay + 28ULL, ns_f); write_u32_le(pay + 32ULL, nw_f);
    write_u32_le(pay + 40ULL, 65536u); write_u32_le(pay + 44ULL, ws->n_cert_aux);
    for (u32 i = 0u; i < nw_f; i = i + 1u) {
      write_u32_le(pay + 64ULL + static_cast<u64>(i) * 4ULL, ws->step_words[i]); }
    for (u32 b = 0u; b < ws->n_cert_aux; b = b + 1u) { pay[c_ax + b] = ws->cert_aux[b]; } } else {
    u32 *v2t = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->n_bvars + 2u) * 4ULL, 8ULL));
    if (v2t == nullptr) { return NOP_UNKNOWN; }
    for (u32 b = 0u; b < ws->n_bvars; b = b + 1u) {
      u32 t = ws->bvars[b].tid; v2t[b + 1u] = (t < ar->n_nodes) ? t : ar->tid_false; }
    ws->close_req.var_to_tid = v2t; ws->close_req.cl_off = ws->base_cl_off;
    ws->close_req.cl_len = ws->base_cl_len; ws->close_req.cl_lits = ws->base_lits;
    ws->close_req.step_words = ws->step_words; ws->close_req.pre_aux = ws->cert_aux;
    ws->close_req.false_tid = ar->tid_false; ws->close_req.n_vars = ws->n_bvars;
    ws->close_req.n_clauses = ws->n_base_cl; ws->close_req.n_steps = ws->n_cpcp_steps;
    ws->close_req.n_step_words = ws->n_step_words; ws->close_req.pre_aux_len = ws->n_cert_aux;
    clen = sundance_lira_close_cpcp_lrat(ws->heap, &ws->close_req, pay, pay_cap);
    if (clen == 0ULL) { return NOP_UNKNOWN; }
    nst_out = ws->n_cpcp_steps + 1u; }
  write_u32_le(out_ptr + 0ULL, 0x52504353u); write_u32_le(out_ptr + 4ULL, 20u);
  write_u32_le(out_ptr + 8ULL, 32u); write_u32_le(out_ptr + 12ULL, static_cast<u32>(out_plen));
  write_u32_le(out_ptr + 16ULL, static_cast<u32>(pay_off));
  write_u32_le(out_ptr + 20ULL, static_cast<u32>(clen));
  write_u32_le(out_ptr + 24ULL, nst_out); write_u32_le(out_ptr + 28ULL, 1u); return NOP_UNSAT; }
} // namespace sundance::nop
"

def nopCombineFns : List Fn :=
  nopCombineBaseFns ++ nop_dt_fns ++ nop_quant_fns ++ nop_theories_fns ++
  nop_solver_fns ++ nop_entry_fns

end -- @[expose] public section

#guard nopCombineFns.all (fun f => f.as.length <= 6)
#guard (nopCombineFns.map Fn.name).eraseDups.length == nopCombineFns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem nopCombineFns_wf : ∀ f ∈ nopCombineFns, f.Wf :=
  append_wf (append_wf (append_wf (append_wf (append_wf nopCombineBaseFns_wf nop_dt_fns_wf)
    nop_quant_fns_wf) nop_theories_fns_wf) nop_solver_fns_wf) nop_entry_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.NopCombine
