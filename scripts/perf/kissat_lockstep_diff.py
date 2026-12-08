#!/usr/bin/env python3
"""Kissat Lockstep State-Diff Harness vs Upstream Kissat 4.0.4 (KIS-2 / FID-COMPACT-3).

Extracts C0-direct Kissat (`bench/kissat/extract_c0_direct.py`) and upstream Kissat 4.0.4
into an isolated scratch directory (default `/tmp/kis2_diff/`), injects symmetric
zero-perturbation trace & state-snapshot hooks across CDCL search, reduce/collect/compact,
probe/eliminate, conflict analysis, and decision boundaries, and pinpoints the exact first
divergence event (function/event, conflict, search_ticks, watch list, binary watch, VMTF
queue, VSIDS heap, trail, or arena clause) on any CNF or across the 107-CNF suite.

Pure Python 3 stdlib only; never modifies repository source files.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterable

sys.dont_write_bytecode = True

ROOT = pathlib.Path(__file__).resolve().parents[2]
DEFAULT_WORK_DIR = pathlib.Path("/tmp/kis2_diff")
DEFAULT_WORK_BYTES = 512 * 1024 * 1024
DEFAULT_FUEL = 10**15
DEFAULT_MAX_EVENTS = 5_000_000
DEFAULT_TIMEOUT_S = 45.0

DEFAULT_REF_SRC_CANDIDATES: tuple[pathlib.Path, ...] = (
    pathlib.Path("/scratch/kissat-ref-clang/src"),
    pathlib.Path("/google/src/head/depot/google3/third_party/kissat/src"),
)

HASH_KEYS: tuple[str, ...] = (
    "h_wsize",
    "h_binw",
    "h_lgw",
    "h_queue",
    "h_heap",
    "h_trail",
    "h_phases",
    "h_arena",
)

SCALAR_COMPARE_KEYS: tuple[str, ...] = (
    "ev",
    "cfl",
    "ticks",
    "vars",
    "active",
    "unass",
    "lvl",
    "trl",
    "prop",
    "unfl",
    "irred",
    "red",
    "bin",
    "stable",
    "red_cnt",
    "rst_cnt",
    "sw_cnt",
    "dec_lit",
    "q_srch",
    "q_last",
    "hp_top",
    "res",
)


KIS2_COMMON_C_SNIPPET = r"""
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *kis2_fp = NULL;
static int kis2_inited = 0;
static uint64_t kis2_seq = 0;
static uint64_t kis2_max_events = 5000000ULL;
static uint64_t kis2_hash_stride = 0ULL;
static uint64_t kis2_dump_seq_a = ~0ULL;
static uint64_t kis2_dump_seq_b = ~0ULL;
static FILE *kis2_dump_fp = NULL;

static inline uint64_t kis2_fnv_init(void) {
  return 14695981039346656037ULL;
}

static inline uint64_t kis2_fnv_u64(uint64_t h, uint64_t v) {
  for (int b = 0; b < 8; b++) {
    h ^= (v & 0xFFULL);
    h *= 1099511628211ULL;
    v >>= 8;
  }
  return h;
}

static void kis2_ensure_init(void) {
  if (kis2_inited) return;
  kis2_inited = 1;
  const char *p = getenv("KIS2_TRACE_OUT");
  if (p && p[0]) {
    if (strcmp(p, "-") == 0) {
      kis2_fp = stdout;
    } else {
      kis2_fp = fopen(p, "w");
    }
    if (kis2_fp) {
      setvbuf(kis2_fp, NULL, _IOFBF, 65536);
    }
  }
  const char *mx = getenv("KIS2_MAX_EVENTS");
  if (mx && mx[0]) kis2_max_events = (uint64_t)strtoull(mx, NULL, 10);
  const char *hs = getenv("KIS2_HASH_STRIDE");
  if (hs && hs[0]) kis2_hash_stride = (uint64_t)strtoull(hs, NULL, 10);
  const char *ds = getenv("KIS2_DUMP_SEQS");
  if (ds && ds[0]) {
    char *endp = NULL;
    kis2_dump_seq_a = (uint64_t)strtoull(ds, &endp, 10);
    if (endp && *endp == ',') {
      kis2_dump_seq_b = (uint64_t)strtoull(endp + 1, NULL, 10);
    }
  }
  const char *df = getenv("KIS2_DUMP_FILE");
  if (df && df[0]) {
    kis2_dump_fp = fopen(df, "w");
  }
}

static inline int kis2_wants_dump(uint64_t seq) {
  return kis2_dump_fp != NULL && (seq == kis2_dump_seq_a || seq == kis2_dump_seq_b);
}

static inline void kis2_maybe_stop_after(uint64_t seq) {
  if (kis2_dump_fp != NULL) {
    uint64_t stop_at = (kis2_dump_seq_b != ~0ULL && kis2_dump_seq_b >= kis2_dump_seq_a)
                           ? kis2_dump_seq_b
                           : kis2_dump_seq_a;
    if (stop_at != ~0ULL && seq >= stop_at) {
      if (kis2_fp && kis2_fp != stdout) fclose(kis2_fp);
      fclose(kis2_dump_fp);
      _Exit(0);
    }
  }
  if (kis2_fp && seq >= kis2_max_events) {
    if (kis2_fp != stdout) fclose(kis2_fp);
    if (kis2_dump_fp) fclose(kis2_dump_fp);
    _Exit(0);
  }
}
"""


KIS2_C0_HEADER = (
    "#ifndef KIS2_TRACE_C0_H\n#define KIS2_TRACE_C0_H\n"
    + KIS2_COMMON_C_SNIPPET
    + r"""
#define KIS2_PH_GLUE_MASK 0x7FFFFu
#define KIS2_PH_GARB      0x00080000u
#define KIS2_PH_RED       0x00400000u
#define KIS2_PW_BIN_FLAG  0x80000000u
#define KIS2_PW_LIT_MASK  0x7FFFFFFFu
#define KIS2_FL_ACTIVE    1u

static uint64_t kis2_c0_clause_sig(const u32 *ar, u64 alen, u32 cref,
                                   u32 *out_red, u32 *out_garb, u32 *out_sz,
                                   u32 *out_l0, u32 *out_l1) {
  if ((u64)cref + 3ULL > alen) {
    *out_red = 0; *out_garb = 1; *out_sz = 0; *out_l0 = 0; *out_l1 = 0;
    return 0ULL;
  }
  u32 hdr = ar[cref];
  u32 sz = ar[(u64)cref + 2ULL];
  *out_garb = (hdr & KIS2_PH_GARB) ? 1u : 0u;
  *out_red = (hdr & KIS2_PH_RED) ? 1u : 0u;
  *out_sz = sz;
  *out_l0 = (sz >= 1u && (u64)cref + 4ULL <= alen) ? ar[(u64)cref + 3ULL] : 0u;
  *out_l1 = (sz >= 2u && (u64)cref + 5ULL <= alen) ? ar[(u64)cref + 4ULL] : 0u;
  uint64_t ch = kis2_fnv_init();
  for (u32 i = 0; i < sz && (u64)cref + 3ULL + (u64)i < alen; i++) {
    ch = kis2_fnv_u64(ch, (uint64_t)ar[(u64)cref + 3ULL + (u64)i]);
  }
  return ch;
}

static void kis2_c0_compute_hashes(FullHdr *h, uint64_t out_h[8], uint64_t *out_act) {
  u64 cv = h->cur_vars;
  u64 nlits = cv << 1;
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *trl = (u32 *)h->trail;
  u32 *ftrl = (u32 *)h->frame_trail;
  u32 *fdec = (u32 *)h->frame_dec;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *qp = (u32 *)h->q_prev;
  u32 *qn = (u32 *)h->q_next;
  u32 *qs = (u32 *)h->q_stamp;
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;
  i8 *ph = (i8 *)h->phases;
  i8 *ptgt = (i8 *)h->phases_target;
  i8 *pbst = (i8 *)h->phases_best;

  uint64_t hwsize = kis2_fnv_init();
  uint64_t hbinw = kis2_fnv_init();
  uint64_t hlgw = kis2_fnv_init();
  for (u64 lit = 0; lit < nlits; lit++) {
    u64 off = (u64)wvec[lit << 1];
    u64 sz = (u64)wvec[(lit << 1) + 1ULL];
    hwsize = kis2_fnv_u64(kis2_fnv_u64(hwsize, lit), sz);
    u64 p = off;
    u64 end = off + sz;
    u64 idx = 0;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & KIS2_PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & KIS2_PW_LIT_MASK;
        hbinw = kis2_fnv_u64(kis2_fnv_u64(hbinw, lit), (uint64_t)ot);
        hlgw = kis2_fnv_u64(kis2_fnv_u64(kis2_fnv_u64(kis2_fnv_u64(hlgw, lit), idx), 1ULL), ot);
        p += 1ULL;
      } else if (p + 1ULL < end) {
        u32 cref = wstk[p + 1ULL];
        u32 cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
        uint64_t csig = kis2_c0_clause_sig(ar, h->arena_len, cref, &cred, &cgarb, &csz, &cl0, &cl1);
        hlgw = kis2_fnv_u64(hlgw, lit);
        hlgw = kis2_fnv_u64(hlgw, idx);
        hlgw = kis2_fnv_u64(hlgw, 0ULL);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)w0);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cgarb);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cred);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)csz);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cl0);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cl1);
        hlgw = kis2_fnv_u64(hlgw, csig);
        p += 2ULL;
      } else {
        break;
      }
      idx++;
    }
  }

  uint64_t hq = kis2_fnv_init();
  hq = kis2_fnv_u64(hq, (uint64_t)(uint32_t)h->q_first);
  hq = kis2_fnv_u64(hq, (uint64_t)(uint32_t)h->q_last);
  hq = kis2_fnv_u64(hq, (uint64_t)(uint32_t)h->q_search_idx);
  u64 qcur = h->q_first;
  u64 qsteps = 0;
  while (qcur < cv && qsteps < cv) {
    hq = kis2_fnv_u64(hq, qsteps);
    hq = kis2_fnv_u64(hq, qcur);
    hq = kis2_fnv_u64(hq, (uint64_t)qp[qcur]);
    qcur = (u64)qn[qcur];
    qsteps++;
  }

  uint64_t hhp = kis2_fnv_init();
  hhp = kis2_fnv_u64(hhp, h->heap_len);
  hhp = kis2_fnv_u64(hhp, h->scinc);
  for (u64 i = 0; i < h->heap_len && i < cv; i++) {
    hhp = kis2_fnv_u64(hhp, (uint64_t)hp[i]);
  }
  uint64_t act_cnt = 0;
  for (u64 v = 0; v < cv; v++) {
    u32 active = (fl[v] & KIS2_FL_ACTIVE) ? 1u : 0u;
    if (active) {
      act_cnt++;
      hhp = kis2_fnv_u64(hhp, v);
      hhp = kis2_fnv_u64(hhp, sc[v]);
      hhp = kis2_fnv_u64(hhp, (uint64_t)ps[v]);
    }
  }
  *out_act = act_cnt;

  int fl0 = (h->cur_level == 0ULL && h->propagated >= h->trail_end && h->unflushed > 0ULL);
  u64 eff_trl = fl0 ? 0ULL : h->trail_end;
  u64 eff_prop = fl0 ? 0ULL : h->propagated;
  u64 eff_unfl = fl0 ? 0ULL : h->unflushed;
  uint64_t htrl = kis2_fnv_init();
  htrl = kis2_fnv_u64(htrl, h->cur_level);
  htrl = kis2_fnv_u64(htrl, eff_trl);
  htrl = kis2_fnv_u64(htrl, eff_prop);
  htrl = kis2_fnv_u64(htrl, eff_unfl);
  for (u64 i = 0; i < eff_trl; i++) {
    u32 tl = trl[i];
    u32 tv = tl >> 1;
    htrl = kis2_fnv_u64(htrl, (uint64_t)tl);
    htrl = kis2_fnv_u64(htrl, (tv < cv) ? (uint64_t)lvl[tv] : 0xFFFFFFFFULL);
  }
  for (u64 l = 1; l <= h->cur_level; l++) {
    htrl = kis2_fnv_u64(htrl, (uint64_t)fdec[l]);
    htrl = kis2_fnv_u64(htrl, (uint64_t)ftrl[l]);
  }

  uint64_t hph = kis2_fnv_init();
  hph = kis2_fnv_u64(hph, h->target_assigned);
  hph = kis2_fnv_u64(hph, h->best_assigned);
  for (u64 v = 0; v < cv; v++) {
    u32 active = (fl[v] & KIS2_FL_ACTIVE) ? 1u : 0u;
    hph = kis2_fnv_u64(hph, v);
    hph = kis2_fnv_u64(hph, (uint64_t)active);
    hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)vals[v << 1]);
    if (active) {
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)ph[v]);
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)ptgt[v]);
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)pbst[v]);
    }
  }

  uint64_t har = kis2_fnv_init();
  u64 alen = h->arena_len;
  u64 pos = 0;
  uint64_t ord = 0;
  uint64_t fred_ord = 0xFFFFFFFFULL;
  while (pos < alen) {
    if (pos + 3ULL > alen) break;
    u32 hdr = ar[pos];
    u32 sz = ar[pos + 2ULL];
    u64 npos = (u64)kissat_arena_next(h, (u32)pos);
    if ((hdr & KIS2_PH_GARB) == 0u && sz >= 2u && pos + 3ULL + (u64)sz <= alen) {
      if (pos == h->first_reducible) fred_ord = ord;
      u32 red = (hdr & KIS2_PH_RED) ? 1u : 0u;
      u32 glue = hdr & KIS2_PH_GLUE_MASK;
      u32 used = (hdr >> 27) & 31u;
      u32 srch = ar[pos + 1ULL];
      har = kis2_fnv_u64(har, ord);
      har = kis2_fnv_u64(har, (uint64_t)red);
      har = kis2_fnv_u64(har, (uint64_t)glue);
      har = kis2_fnv_u64(har, (uint64_t)used);
      har = kis2_fnv_u64(har, (uint64_t)srch);
      har = kis2_fnv_u64(har, (uint64_t)sz);
      for (u32 k = 0; k < sz; k++) {
        har = kis2_fnv_u64(har, (uint64_t)ar[pos + 3ULL + (u64)k]);
      }
      ord++;
    }
    if (npos <= pos) break;
    pos = npos;
  }
  har = kis2_fnv_u64(har, fred_ord);

  out_h[0] = hwsize;
  out_h[1] = hbinw;
  out_h[2] = hlgw;
  out_h[3] = hq;
  out_h[4] = hhp;
  out_h[5] = htrl;
  out_h[6] = hph;
  out_h[7] = har;
}

static void kis2_c0_dump_snapshot(FullHdr *h, uint64_t seq, const char *ev, uint64_t res_code) {
  if (!kis2_dump_fp) return;
  u64 cv = h->cur_vars;
  u64 nlits = cv << 1;
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *trl = (u32 *)h->trail;
  u32 *ftrl = (u32 *)h->frame_trail;
  u32 *fdec = (u32 *)h->frame_dec;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *qp = (u32 *)h->q_prev;
  u32 *qn = (u32 *)h->q_next;
  u32 *qs = (u32 *)h->q_stamp;
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u64 *sc = (u64 *)h->score;

  fprintf(kis2_dump_fp, "{\"seq\":%" PRIu64 ",\"ev\":\"%s\",\"res\":%" PRIu64 ",", seq, ev, res_code);
  fprintf(kis2_dump_fp, "\"cfl\":%" PRIu64 ",\"ticks\":%" PRIu64 ",\"vars\":%" PRIu64 ",",
          (uint64_t)h->conflicts, (uint64_t)h->search_ticks, (uint64_t)cv);
  fprintf(kis2_dump_fp, "\"unass\":%" PRIu64 ",\"lvl\":%" PRIu64 ",\"trl\":%" PRIu64 ",",
          (uint64_t)h->unassigned, (uint64_t)h->cur_level, (uint64_t)h->trail_end);
  fprintf(kis2_dump_fp, "\"prop\":%" PRIu64 ",\"unfl\":%" PRIu64 ",\"stable\":%" PRIu64 ",",
          (uint64_t)h->propagated, (uint64_t)h->unflushed, (uint64_t)(h->stable ? 1 : 0));
  fprintf(kis2_dump_fp, "\"irred\":%" PRIu64 ",\"red\":%" PRIu64 ",\"bin\":%" PRIu64 ",",
          (uint64_t)h->num_irred, (uint64_t)h->num_redundant, (uint64_t)h->num_binary);
  fprintf(kis2_dump_fp, "\"elim_lim\":%" PRIu64 ",\"probe_lim\":%" PRIu64 ",\"red_lim\":%" PRIu64 ",",
          (uint64_t)h->elim_limit, (uint64_t)h->probe_limit, (uint64_t)h->reduce_limit);

  fprintf(kis2_dump_fp, "\"trail\":[");
  for (u64 i = 0; i < h->trail_end; i++) {
    u32 tl = trl[i];
    u32 tv = tl >> 1;
    fprintf(kis2_dump_fp, "%s[%" PRIu32 ",%" PRIu32 "]", i ? "," : "", tl, (tv < cv) ? lvl[tv] : 0u);
  }
  fprintf(kis2_dump_fp, "],\"frames\":[");
  for (u64 l = 1; l <= h->cur_level; l++) {
    fprintf(kis2_dump_fp, "%s[%" PRIu64 ",%" PRIu32 ",%" PRIu32 "]",
            (l > 1) ? "," : "", (uint64_t)l, fdec[l], ftrl[l]);
  }
  fprintf(kis2_dump_fp, "],\"queue\":{\"first\":%" PRIu32 ",\"last\":%" PRIu32
          ",\"stamp\":%" PRIu32 ",\"srch_idx\":%" PRIu32 ",\"srch_st\":%" PRIu32 ",\"order\":[",
          (uint32_t)h->q_first, (uint32_t)h->q_last, (uint32_t)h->q_cur_stamp,
          (uint32_t)h->q_search_idx, (uint32_t)h->q_search_stamp);
  u64 qcur = h->q_first, qsteps = 0;
  while (qcur < cv && qsteps < cv) {
    fprintf(kis2_dump_fp, "%s[%" PRIu64 ",%" PRIu32 ",%" PRIu32 "]",
            qsteps ? "," : "", (uint64_t)qcur, qs[qcur], qp[qcur]);
    qcur = (u64)qn[qcur];
    qsteps++;
  }
  fprintf(kis2_dump_fp, "]},\"heap\":{\"len\":%" PRIu64 ",\"scinc\":\"%016" PRIx64 "\",\"stack\":[",
          (uint64_t)h->heap_len, (uint64_t)h->scinc);
  for (u64 i = 0; i < h->heap_len && i < cv; i++) {
    fprintf(kis2_dump_fp, "%s%" PRIu32, i ? "," : "", hp[i]);
  }
  fprintf(kis2_dump_fp, "],\"scores\":[");
  int first_sc = 1;
  for (u64 v = 0; v < cv; v++) {
    if (fl[v] & KIS2_FL_ACTIVE) {
      fprintf(kis2_dump_fp, "%s[%" PRIu64 ",\"%016" PRIx64 "\",%" PRIu32 "]",
              first_sc ? "" : ",", (uint64_t)v, (uint64_t)sc[v], ps[v]);
      first_sc = 0;
    }
  }
  fprintf(kis2_dump_fp, "]},\"watches\":[");
  for (u64 lit = 0; lit < nlits; lit++) {
    u64 off = (u64)wvec[lit << 1];
    u64 sz = (u64)wvec[(lit << 1) + 1ULL];
    fprintf(kis2_dump_fp, "%s[", lit ? "," : "");
    u64 p = off, end = off + sz;
    int first_w = 1;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & KIS2_PW_BIN_FLAG) != 0u) {
        fprintf(kis2_dump_fp, "%s\"B:%" PRIu32 "\"", first_w ? "" : ",", w0 & KIS2_PW_LIT_MASK);
        p += 1ULL;
      } else if (p + 1ULL < end) {
        u32 cref = wstk[p + 1ULL];
        u32 cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
        uint64_t csig = kis2_c0_clause_sig(ar, h->arena_len, cref, &cred, &cgarb, &csz, &cl0, &cl1);
        fprintf(kis2_dump_fp, "%s\"L:%" PRIu32 ":g=%" PRIu32 ":r=%" PRIu32 ":s=%" PRIu32
                ":%" PRIu32 ",%" PRIu32 ":%016" PRIx64 "\"",
                first_w ? "" : ",", w0, cgarb, cred, csz, cl0, cl1, csig);
        p += 2ULL;
      } else {
        break;
      }
      first_w = 0;
    }
    fprintf(kis2_dump_fp, "]");
  }
  fprintf(kis2_dump_fp, "],\"arena\":[");
  u64 pos = 0, alen = h->arena_len, ord = 0;
  while (pos < alen) {
    if (pos + 3ULL > alen) break;
    u32 hdr = ar[pos], sz = ar[pos + 2ULL];
    u64 npos = (u64)kissat_arena_next(h, (u32)pos);
    if ((hdr & KIS2_PH_GARB) == 0u && sz >= 2u && pos + 3ULL + (u64)sz <= alen) {
      u32 cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
      uint64_t csig = kis2_c0_clause_sig(ar, alen, (u32)pos, &cred, &cgarb, &csz, &cl0, &cl1);
      fprintf(kis2_dump_fp, "%s[%" PRIu64 ",%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",%" PRIu32
              ",%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",\"%016" PRIx64 "\"]",
              ord ? "," : "", (uint64_t)ord, cred, hdr & KIS2_PH_GLUE_MASK, (hdr >> 27) & 31u,
              ar[pos + 1ULL], csz, cl0, cl1, csig);
      ord++;
    }
    if (npos <= pos) break;
    pos = npos;
  }
  fprintf(kis2_dump_fp, "]}\n");
  fflush(kis2_dump_fp);
}

static void kis2_c0_emit(FullHdr *h, const char *ev, int full_hash, uint64_t res_code) {
  kis2_ensure_init();
  if (!kis2_fp && !kis2_dump_fp) return;
  uint64_t seq = ++kis2_seq;
  int do_hash = full_hash || kis2_wants_dump(seq) ||
                (kis2_hash_stride > 0ULL && (seq % kis2_hash_stride == 0ULL));
  uint64_t hashes[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  uint64_t act_cnt = 0;
  if (do_hash) {
    kis2_c0_compute_hashes(h, hashes, &act_cnt);
  } else {
    u32 *fl = (u32 *)h->flags;
    for (u64 v = 0; v < h->cur_vars; v++) {
      if (fl[v] & KIS2_FL_ACTIVE) act_cnt++;
    }
  }
  u32 *fdec = (u32 *)h->frame_dec;
  u32 *hp = (u32 *)h->heap;
  uint32_t dec_lit = (h->cur_level > 0ULL && h->cur_level <= h->max_vars)
                         ? fdec[h->cur_level]
                         : 0xFFFFFFFFu;
  uint32_t hp_top = (h->heap_len > 0ULL && h->heap_len <= h->cur_vars) ? hp[0] : 0xFFFFFFFFu;
  int fl0 = (h->cur_level == 0ULL && h->propagated >= h->trail_end && h->unflushed > 0ULL);
  u64 eff_trl = fl0 ? 0ULL : h->trail_end;
  u64 eff_prop = fl0 ? 0ULL : h->propagated;
  u64 eff_unfl = fl0 ? 0ULL : h->unflushed;
  if (kis2_fp) {
    fprintf(kis2_fp,
            "KIS2\tseq=%" PRIu64 "\tev=%s\tcfl=%" PRIu64 "\tticks=%" PRIu64
            "\tvars=%" PRIu64 "\tactive=%" PRIu64 "\tunass=%" PRIu64
            "\tlvl=%" PRIu64 "\ttrl=%" PRIu64 "\tprop=%" PRIu64 "\tunfl=%" PRIu64
            "\tirred=%" PRIu64 "\tred=%" PRIu64 "\tbin=%" PRIu64 "\tstable=%" PRIu64
            "\tred_cnt=%" PRIu64 "\trst_cnt=%" PRIu64 "\tsw_cnt=%" PRIu64
            "\tdec_lit=%" PRIu32 "\tlrn_lits=%" PRIu64
            "\tq_srch=%" PRIu32 "\tq_last=%" PRIu32 "\thp_top=%" PRIu32
            "\tres=%" PRIu64 "\thashed=%d",
            seq, ev, (uint64_t)h->conflicts, (uint64_t)h->search_ticks,
            (uint64_t)h->cur_vars, act_cnt, (uint64_t)h->unassigned,
            (uint64_t)h->cur_level, (uint64_t)eff_trl,
            (uint64_t)eff_prop, (uint64_t)eff_unfl,
            (uint64_t)h->num_irred, (uint64_t)h->num_redundant, (uint64_t)h->num_binary,
            (uint64_t)(h->stable ? 1 : 0), (uint64_t)h->reductions,
            (uint64_t)h->restarts, (uint64_t)h->switched,
            dec_lit, (uint64_t)h->learned_lits,
            (uint32_t)h->q_search_idx, (uint32_t)h->q_last, hp_top,
            res_code, do_hash ? 1 : 0);
    if (do_hash) {
      fprintf(kis2_fp,
              "\th_wsize=%016" PRIx64 "\th_binw=%016" PRIx64 "\th_lgw=%016" PRIx64
              "\th_queue=%016" PRIx64 "\th_heap=%016" PRIx64 "\th_trail=%016" PRIx64
              "\th_phases=%016" PRIx64 "\th_arena=%016" PRIx64,
              hashes[0], hashes[1], hashes[2], hashes[3],
              hashes[4], hashes[5], hashes[6], hashes[7]);
    }
    fputc('\n', kis2_fp);
    if (full_hash || strcmp(ev, "SOLVE_END") == 0) fflush(kis2_fp);
  }
  if (kis2_wants_dump(seq)) {
    kis2_c0_dump_snapshot(h, seq, ev, res_code);
  }
  kis2_maybe_stop_after(seq);
}
#endif
"""
)


KIS2_C1_HEADER = (
    "#ifndef KIS2_TRACE_C1_H\n#define KIS2_TRACE_C1_H\n"
    + KIS2_COMMON_C_SNIPPET
    + r"""
static uint64_t kis2_c1_clause_sig(kissat *solver, reference ref,
                                   unsigned *out_red, unsigned *out_garb,
                                   unsigned *out_sz, unsigned *out_l0,
                                   unsigned *out_l1) {
  size_t asz = SIZE_STACK(solver->arena);
  if ((size_t)ref >= asz) {
    *out_red = 0; *out_garb = 1; *out_sz = 0; *out_l0 = 0; *out_l1 = 0;
    return 0ULL;
  }
  clause *c = kissat_unchecked_dereference_clause(solver, ref);
  *out_garb = c->garbage ? 1u : 0u;
  *out_red = c->redundant ? 1u : 0u;
  *out_sz = c->size;
  *out_l0 = c->size >= 1u ? c->lits[0] : 0u;
  *out_l1 = c->size >= 2u ? c->lits[1] : 0u;
  uint64_t ch = kis2_fnv_init();
  for (unsigned i = 0; i < c->size; i++) {
    ch = kis2_fnv_u64(ch, (uint64_t)c->lits[i]);
  }
  return ch;
}

static void kis2_c1_compute_hashes(kissat *solver, uint64_t out_h[8], uint64_t *out_act) {
  unsigned cv = solver->vars;
  unsigned nlits = 2u * cv;

  uint64_t hwsize = kis2_fnv_init();
  uint64_t hbinw = kis2_fnv_init();
  uint64_t hlgw = kis2_fnv_init();
  for (unsigned lit = 0; lit < nlits; lit++) {
    watches *ws = &WATCHES(lit);
    size_t sz = SIZE_WATCHES(*ws);
    hwsize = kis2_fnv_u64(kis2_fnv_u64(hwsize, (uint64_t)lit), (uint64_t)sz);
    watch *p = BEGIN_WATCHES(*ws);
    watch *end = END_WATCHES(*ws);
    uint64_t idx = 0;
    while (p < end) {
      watch head = *p++;
      if (head.type.binary) {
        unsigned ot = head.binary.lit;
        hbinw = kis2_fnv_u64(kis2_fnv_u64(hbinw, (uint64_t)lit), (uint64_t)ot);
        hlgw = kis2_fnv_u64(kis2_fnv_u64(kis2_fnv_u64(kis2_fnv_u64(hlgw, lit), idx), 1ULL), ot);
      } else if (p < end) {
        watch tail = *p++;
        unsigned cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
        uint64_t csig = kis2_c1_clause_sig(solver, tail.large.ref, &cred, &cgarb, &csz, &cl0, &cl1);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)lit);
        hlgw = kis2_fnv_u64(hlgw, idx);
        hlgw = kis2_fnv_u64(hlgw, 0ULL);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)head.blocking.lit);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cgarb);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cred);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)csz);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cl0);
        hlgw = kis2_fnv_u64(hlgw, (uint64_t)cl1);
        hlgw = kis2_fnv_u64(hlgw, csig);
      } else {
        break;
      }
      idx++;
    }
  }

  uint64_t hq = kis2_fnv_init();
  hq = kis2_fnv_u64(hq, (uint64_t)solver->queue.first);
  hq = kis2_fnv_u64(hq, (uint64_t)solver->queue.last);
  hq = kis2_fnv_u64(hq, (uint64_t)solver->queue.search.idx);
  unsigned qcur = solver->queue.first;
  unsigned qsteps = 0;
  while (!DISCONNECTED(qcur) && qcur < cv && qsteps < cv) {
    hq = kis2_fnv_u64(hq, (uint64_t)qsteps);
    hq = kis2_fnv_u64(hq, (uint64_t)qcur);
    hq = kis2_fnv_u64(hq, (uint64_t)solver->links[qcur].prev);
    qcur = solver->links[qcur].next;
    qsteps++;
  }

  heap *scores = &solver->scores;
  size_t hlen = SIZE_STACK(scores->stack);
  uint64_t scinc_u = 0;
  memcpy(&scinc_u, &solver->scinc, sizeof(uint64_t));
  uint64_t hhp = kis2_fnv_init();
  hhp = kis2_fnv_u64(hhp, (uint64_t)hlen);
  hhp = kis2_fnv_u64(hhp, scinc_u);
  for (size_t i = 0; i < hlen; i++) {
    hhp = kis2_fnv_u64(hhp, (uint64_t)PEEK_STACK(scores->stack, i));
  }
  uint64_t act_cnt = 0;
  for (unsigned v = 0; v < cv; v++) {
    unsigned active = solver->flags[v].active ? 1u : 0u;
    if (active) {
      act_cnt++;
      double sv = kissat_get_heap_score(scores, v);
      uint64_t sv_u = 0;
      memcpy(&sv_u, &sv, sizeof(uint64_t));
      unsigned pv = kissat_get_heap_pos(scores, v);
      hhp = kis2_fnv_u64(hhp, (uint64_t)v);
      hhp = kis2_fnv_u64(hhp, sv_u);
      hhp = kis2_fnv_u64(hhp, (uint64_t)pv);
    }
  }
  *out_act = act_cnt;

  size_t tsz = SIZE_ARRAY(solver->trail);
  size_t prop_off = (size_t)(solver->propagate - BEGIN_ARRAY(solver->trail));
  uint64_t htrl = kis2_fnv_init();
  htrl = kis2_fnv_u64(htrl, (uint64_t)solver->level);
  htrl = kis2_fnv_u64(htrl, (uint64_t)tsz);
  htrl = kis2_fnv_u64(htrl, (uint64_t)prop_off);
  htrl = kis2_fnv_u64(htrl, (uint64_t)solver->unflushed);
  for (size_t i = 0; i < tsz; i++) {
    unsigned tl = PEEK_ARRAY(solver->trail, i);
    unsigned tv = IDX(tl);
    htrl = kis2_fnv_u64(htrl, (uint64_t)tl);
    htrl = kis2_fnv_u64(htrl, tv < cv ? (uint64_t)solver->assigned[tv].level : 0xFFFFFFFFULL);
  }
  for (unsigned l = 1; l <= solver->level; l++) {
    frame *fr = &FRAME(l);
    htrl = kis2_fnv_u64(htrl, (uint64_t)fr->decision);
    htrl = kis2_fnv_u64(htrl, (uint64_t)fr->trail);
  }

  uint64_t hph = kis2_fnv_init();
  hph = kis2_fnv_u64(hph, (uint64_t)solver->target_assigned);
  hph = kis2_fnv_u64(hph, (uint64_t)solver->best_assigned);
  for (unsigned v = 0; v < cv; v++) {
    unsigned active = solver->flags[v].active ? 1u : 0u;
    hph = kis2_fnv_u64(hph, (uint64_t)v);
    hph = kis2_fnv_u64(hph, (uint64_t)active);
    hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)solver->values[2u * v]);
    if (active) {
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)solver->phases.saved[v]);
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)solver->phases.target[v]);
      hph = kis2_fnv_u64(hph, (uint64_t)(int64_t)solver->phases.best[v]);
    }
  }

  uint64_t har = kis2_fnv_init();
  ward *arena_beg = BEGIN_STACK(solver->arena);
  clause *cend = (clause *)END_STACK(solver->arena);
  uint64_t ord = 0;
  uint64_t fred_ord = 0xFFFFFFFFULL;
  for (clause *c = (clause *)arena_beg; c < cend; c = kissat_next_clause(c)) {
    reference cref = (reference)((ward *)c - arena_beg);
    if (!c->garbage && c->size >= 2u) {
      if (cref == solver->first_reducible) fred_ord = ord;
      har = kis2_fnv_u64(har, ord);
      har = kis2_fnv_u64(har, (uint64_t)(c->redundant ? 1u : 0u));
      har = kis2_fnv_u64(har, (uint64_t)c->glue);
      har = kis2_fnv_u64(har, (uint64_t)c->used);
      har = kis2_fnv_u64(har, (uint64_t)c->searched);
      har = kis2_fnv_u64(har, (uint64_t)c->size);
      for (unsigned k = 0; k < c->size; k++) {
        har = kis2_fnv_u64(har, (uint64_t)c->lits[k]);
      }
      ord++;
    }
  }
  har = kis2_fnv_u64(har, fred_ord);

  out_h[0] = hwsize;
  out_h[1] = hbinw;
  out_h[2] = hlgw;
  out_h[3] = hq;
  out_h[4] = hhp;
  out_h[5] = htrl;
  out_h[6] = hph;
  out_h[7] = har;
}

static void kis2_c1_dump_snapshot(kissat *solver, uint64_t seq, const char *ev, uint64_t res_code) {
  if (!kis2_dump_fp) return;
  unsigned cv = solver->vars;
  unsigned nlits = 2u * cv;
  size_t tsz = SIZE_ARRAY(solver->trail);
  size_t prop_off = (size_t)(solver->propagate - BEGIN_ARRAY(solver->trail));
  heap *scores = &solver->scores;
  size_t hlen = SIZE_STACK(scores->stack);
  uint64_t scinc_u = 0;
  memcpy(&scinc_u, &solver->scinc, sizeof(uint64_t));

  fprintf(kis2_dump_fp, "{\"seq\":%" PRIu64 ",\"ev\":\"%s\",\"res\":%" PRIu64 ",", seq, ev, res_code);
  fprintf(kis2_dump_fp, "\"cfl\":%" PRIu64 ",\"ticks\":%" PRIu64 ",\"vars\":%u,",
          solver->statistics.conflicts, solver->statistics.search_ticks, cv);
  fprintf(kis2_dump_fp, "\"unass\":%u,\"lvl\":%u,\"trl\":%zu,",
          solver->unassigned, solver->level, tsz);
  fprintf(kis2_dump_fp, "\"prop\":%zu,\"unfl\":%u,\"stable\":%u,",
          prop_off, solver->unflushed, solver->stable ? 1u : 0u);
  fprintf(kis2_dump_fp, "\"irred\":%" PRIu64 ",\"red\":%" PRIu64 ",\"bin\":%" PRIu64 ",",
          solver->statistics.clauses_irredundant, solver->statistics.clauses_redundant,
          solver->statistics.clauses_binary);
  fprintf(kis2_dump_fp, "\"elim_lim\":%" PRIu64 ",\"probe_lim\":%" PRIu64 ",\"red_lim\":%" PRIu64 ",",
          solver->limits.eliminate.conflicts, solver->limits.probe.conflicts,
          solver->limits.reduce.conflicts);

  fprintf(kis2_dump_fp, "\"trail\":[");
  for (size_t i = 0; i < tsz; i++) {
    unsigned tl = PEEK_ARRAY(solver->trail, i);
    unsigned tv = IDX(tl);
    fprintf(kis2_dump_fp, "%s[%u,%u]", i ? "," : "", tl, tv < cv ? solver->assigned[tv].level : 0u);
  }
  fprintf(kis2_dump_fp, "],\"frames\":[");
  for (unsigned l = 1; l <= solver->level; l++) {
    frame *fr = &FRAME(l);
    fprintf(kis2_dump_fp, "%s[%u,%u,%u]", (l > 1) ? "," : "", l, fr->decision, fr->trail);
  }
  fprintf(kis2_dump_fp, "],\"queue\":{\"first\":%u,\"last\":%u,\"stamp\":%u,\"srch_idx\":%u,\"srch_st\":%u,\"order\":[",
          solver->queue.first, solver->queue.last, solver->queue.stamp,
          solver->queue.search.idx, solver->queue.search.stamp);
  unsigned qcur = solver->queue.first, qsteps = 0;
  while (!DISCONNECTED(qcur) && qcur < cv && qsteps < cv) {
    fprintf(kis2_dump_fp, "%s[%u,%u,%u]", qsteps ? "," : "", qcur,
            solver->links[qcur].stamp, solver->links[qcur].prev);
    qcur = solver->links[qcur].next;
    qsteps++;
  }
  fprintf(kis2_dump_fp, "]},\"heap\":{\"len\":%zu,\"scinc\":\"%016" PRIx64 "\",\"stack\":[",
          hlen, scinc_u);
  for (size_t i = 0; i < hlen; i++) {
    fprintf(kis2_dump_fp, "%s%u", i ? "," : "", PEEK_STACK(scores->stack, i));
  }
  fprintf(kis2_dump_fp, "],\"scores\":[");
  int first_sc = 1;
  for (unsigned v = 0; v < cv; v++) {
    if (solver->flags[v].active) {
      double sv = kissat_get_heap_score(scores, v);
      uint64_t sv_u = 0;
      memcpy(&sv_u, &sv, sizeof(uint64_t));
      fprintf(kis2_dump_fp, "%s[%u,\"%016" PRIx64 "\",%u]",
              first_sc ? "" : ",", v, sv_u, kissat_get_heap_pos(scores, v));
      first_sc = 0;
    }
  }
  fprintf(kis2_dump_fp, "]},\"watches\":[");
  for (unsigned lit = 0; lit < nlits; lit++) {
    watches *ws = &WATCHES(lit);
    fprintf(kis2_dump_fp, "%s[", lit ? "," : "");
    watch *p = BEGIN_WATCHES(*ws), *end = END_WATCHES(*ws);
    int first_w = 1;
    while (p < end) {
      watch head = *p++;
      if (head.type.binary) {
        fprintf(kis2_dump_fp, "%s\"B:%u\"", first_w ? "" : ",", head.binary.lit);
      } else if (p < end) {
        watch tail = *p++;
        unsigned cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
        uint64_t csig = kis2_c1_clause_sig(solver, tail.large.ref, &cred, &cgarb, &csz, &cl0, &cl1);
        fprintf(kis2_dump_fp, "%s\"L:%u:g=%u:r=%u:s=%u:%u,%u:%016" PRIx64 "\"",
                first_w ? "" : ",", head.blocking.lit, cgarb, cred, csz, cl0, cl1, csig);
      } else {
        break;
      }
      first_w = 0;
    }
    fprintf(kis2_dump_fp, "]");
  }
  fprintf(kis2_dump_fp, "],\"arena\":[");
  ward *arena_beg = BEGIN_STACK(solver->arena);
  clause *cend = (clause *)END_STACK(solver->arena);
  uint64_t ord = 0;
  for (clause *c = (clause *)arena_beg; c < cend; c = kissat_next_clause(c)) {
    reference cref = (reference)((ward *)c - arena_beg);
    if (!c->garbage && c->size >= 2u) {
      unsigned cred = 0, cgarb = 0, csz = 0, cl0 = 0, cl1 = 0;
      uint64_t csig = kis2_c1_clause_sig(solver, cref, &cred, &cgarb, &csz, &cl0, &cl1);
      fprintf(kis2_dump_fp, "%s[%" PRIu64 ",%u,%u,%u,%u,%u,%u,%u,\"%016" PRIx64 "\"]",
              ord ? "," : "", ord, cred, (unsigned)c->glue, (unsigned)c->used,
              c->searched, csz, cl0, cl1, csig);
      ord++;
    }
  }
  fprintf(kis2_dump_fp, "]}\n");
  fflush(kis2_dump_fp);
}

static void kis2_c1_emit(kissat *solver, const char *ev, int full_hash, uint64_t res_code) {
  kis2_ensure_init();
  if (!kis2_fp && !kis2_dump_fp) return;
  uint64_t seq = ++kis2_seq;
  int do_hash = full_hash || kis2_wants_dump(seq) ||
                (kis2_hash_stride > 0ULL && (seq % kis2_hash_stride == 0ULL));
  uint64_t hashes[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  uint64_t act_cnt = (uint64_t)solver->active;
  if (do_hash) {
    kis2_c1_compute_hashes(solver, hashes, &act_cnt);
  }
  size_t tsz = SIZE_ARRAY(solver->trail);
  size_t prop_off = (size_t)(solver->propagate - BEGIN_ARRAY(solver->trail));
  uint32_t dec_lit = solver->level > 0 ? FRAME(solver->level).decision : 0xFFFFFFFFu;
  size_t hlen = SIZE_STACK(solver->scores.stack);
  uint32_t hp_top = hlen > 0 ? PEEK_STACK(solver->scores.stack, 0) : 0xFFFFFFFFu;
  if (kis2_fp) {
    fprintf(kis2_fp,
            "KIS2\tseq=%" PRIu64 "\tev=%s\tcfl=%" PRIu64 "\tticks=%" PRIu64
            "\tvars=%u\tactive=%" PRIu64 "\tunass=%u"
            "\tlvl=%u\ttrl=%zu\tprop=%zu\tunfl=%u"
            "\tirred=%" PRIu64 "\tred=%" PRIu64 "\tbin=%" PRIu64 "\tstable=%u"
            "\tred_cnt=%" PRIu64 "\trst_cnt=%" PRIu64 "\tsw_cnt=%" PRIu64
            "\tdec_lit=%" PRIu32 "\tlrn_lits=%" PRIu64
            "\tq_srch=%" PRIu32 "\tq_last=%" PRIu32 "\thp_top=%" PRIu32
            "\tres=%" PRIu64 "\thashed=%d",
            seq, ev, solver->statistics.conflicts, solver->statistics.search_ticks,
            solver->vars, act_cnt, solver->unassigned,
            solver->level, tsz, prop_off, solver->unflushed,
            solver->statistics.clauses_irredundant, solver->statistics.clauses_redundant,
            solver->statistics.clauses_binary, solver->stable ? 1u : 0u,
            solver->statistics.reductions, solver->statistics.restarts,
            solver->statistics.switched, dec_lit, solver->statistics.literals_learned,
            (uint32_t)solver->queue.search.idx, (uint32_t)solver->queue.last, hp_top,
            res_code, do_hash ? 1 : 0);
    if (do_hash) {
      fprintf(kis2_fp,
              "\th_wsize=%016" PRIx64 "\th_binw=%016" PRIx64 "\th_lgw=%016" PRIx64
              "\th_queue=%016" PRIx64 "\th_heap=%016" PRIx64 "\th_trail=%016" PRIx64
              "\th_phases=%016" PRIx64 "\th_arena=%016" PRIx64,
              hashes[0], hashes[1], hashes[2], hashes[3],
              hashes[4], hashes[5], hashes[6], hashes[7]);
    }
    fputc('\n', kis2_fp);
    if (full_hash || strcmp(ev, "SOLVE_END") == 0) fflush(kis2_fp);
  }
  if (kis2_wants_dump(seq)) {
    kis2_c1_dump_snapshot(solver, seq, ev, res_code);
  }
  kis2_maybe_stop_after(seq);
}
#endif
"""
)


def resolve_ref_src_dir(explicit: str | None = None) -> pathlib.Path:
    if explicit:
        p = pathlib.Path(explicit)
        if not (p / "collect.c").is_file():
            raise FileNotFoundError(f"Reference Kissat src dir missing collect.c: {p}")
        return p
    for cand in DEFAULT_REF_SRC_CANDIDATES:
        if (cand / "collect.c").is_file():
            return cand
    raise FileNotFoundError(
        "Could not locate upstream Kissat 4.0.4 src/ (checked /scratch/kissat-ref-clang/src "
        "and /google/src/head/depot/google3/third_party/kissat/src)"
    )


def _replace_once(src: str, target: str, repl: str, label: str) -> str:
    cnt = src.count(target)
    if cnt != 1:
        raise RuntimeError(f"Expected 1 occurrence of {label!r}, found {cnt}")
    return src.replace(target, repl, 1)


def inject_c0_instrumentation(c0_split_dir: pathlib.Path) -> None:
    """Write `kis2_trace_c0.h` and instrument `src_Src_Search.c` inside `c0_split_dir`."""
    hdr_path = c0_split_dir / "kis2_trace_c0.h"
    hdr_path.write_text(KIS2_C0_HEADER, encoding="utf-8")

    search_c = c0_split_dir / "src_Src_Search.c"
    txt = search_c.read_text(encoding="utf-8")
    txt = _replace_once(
        txt,
        '#include "kissat_common.h"\n',
        '#include "kissat_common.h"\n#include "kis2_trace_c0.h"\n',
        "c0 include kissat_common.h",
    )
    old_loop = """  kissat_set_watermark(h, M6_WM_ELIM_TICKS, 0ULL);
  while (true) {
    if (h->oom != 0ULL || h->fuel == 0ULL) { h->stable = 0ULL; return 0ULL; }
    u64 pr = kissat_search_propagate(h);
    if (pr == 2ULL) { h->stable = 0ULL; return 0ULL; }
    if (pr == 1ULL) {
      u64 ast = kissat_analyze(h);
      if (ast == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (ast != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if (h->unassigned == 0ULL) {
      h->stable = 0ULL;
      return 10ULL;
    } else if (h->fuel == 0ULL) {
      h->stable = 0ULL;
      return 0ULL;
    } else if (h->num_redundant > 0ULL && h->conflicts >= h->reduce_limit) {
      last_reduce_cfl = h->conflicts;
      h->fuel = h->fuel - 1ULL;
      u64 rr = kissat_reduce(h, false);
      if (rr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (rr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if ((h->stable == 0ULL) ? (h->conflicts >= h->mode_confl_lim)
                                   : (h->search_ticks >= h->mode_tick_lim)) {
      h->fuel = h->fuel - 1ULL;
      kissat_switch_search_mode(h);
    } else if (kissat_restarting(h) != 0ULL) {
      h->fuel = h->fuel - 1ULL;
      kissat_restart(h);
    } else if (h->cur_level == 0ULL && h->conflicts >= reorder_limit) {
      reordered = reordered + 1ULL;
      reorder_limit = h->conflicts + 10000ULL * reordered;
      h->fuel = h->fuel - 1ULL;
      kissat_reorder(h, 256ULL);
    } else if (h->stable != 0ULL && h->conflicts > h->rephase_limit) {
      h->fuel = h->fuel - 1ULL;
      kissat_rephase(h);
    } else if (h->conflicts != last_reduce_cfl && h->conflicts > h->probe_limit) {
      h->fuel = h->fuel - 1ULL;
      u64 sr = kissat_simplify(h, true, false);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if (h->conflicts != last_reduce_cfl && h->conflicts >= h->elim_limit &&
               (h->num_irred + h->num_binary) > 0ULL &&
               kissat_has_elim_candidates(h)) {
      h->fuel = h->fuel - 1ULL;
      u64 sr = kissat_simplify(h, false, true);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else {
      if (kissat_decide(h) == 0ULL) {
        h->stable = 0ULL;
        return (h->unassigned == 0ULL) ? 10ULL : 0ULL;
      }
    }
  }"""

    new_loop = """  kissat_set_watermark(h, M6_WM_ELIM_TICKS, 0ULL);
  kis2_c0_emit(h, "SEARCH_START", 1, 0ULL);
  while (true) {
    if (h->oom != 0ULL || h->fuel == 0ULL) { h->stable = 0ULL; return 0ULL; }
    u64 pr = kissat_search_propagate(h);
    if (pr == 2ULL) { h->stable = 0ULL; return 0ULL; }
    if (pr == 1ULL) {
      u64 ast = kissat_analyze(h);
      if (ast == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (ast != 1ULL) { h->stable = 0ULL; return 0ULL; }
      kis2_c0_emit(h, "ANALYZE_END", 0, 0ULL);
    } else if (h->unassigned == 0ULL) {
      h->stable = 0ULL;
      return 10ULL;
    } else if (h->fuel == 0ULL) {
      h->stable = 0ULL;
      return 0ULL;
    } else if (h->num_redundant > 0ULL && h->conflicts >= h->reduce_limit) {
      last_reduce_cfl = h->conflicts;
      h->fuel = h->fuel - 1ULL;
      kis2_c0_emit(h, "REDUCE_BEGIN", 1, 0ULL);
      u64 rr = kissat_reduce(h, false);
      if (rr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (rr != 1ULL) { h->stable = 0ULL; return 0ULL; }
      kis2_c0_emit(h, "REDUCE_END", 1, 0ULL);
    } else if ((h->stable == 0ULL) ? (h->conflicts >= h->mode_confl_lim)
                                   : (h->search_ticks >= h->mode_tick_lim)) {
      h->fuel = h->fuel - 1ULL;
      kissat_switch_search_mode(h);
      kis2_c0_emit(h, "MODE_SWITCH", 1, 0ULL);
    } else if (kissat_restarting(h) != 0ULL) {
      h->fuel = h->fuel - 1ULL;
      kissat_restart(h);
      kis2_c0_emit(h, "RESTART", 1, 0ULL);
    } else if (h->cur_level == 0ULL && h->conflicts >= reorder_limit) {
      reordered = reordered + 1ULL;
      reorder_limit = h->conflicts + 10000ULL * reordered;
      h->fuel = h->fuel - 1ULL;
      kissat_reorder(h, 256ULL);
      kis2_c0_emit(h, "REORDER", 1, 0ULL);
    } else if (h->stable != 0ULL && h->conflicts > h->rephase_limit) {
      h->fuel = h->fuel - 1ULL;
      kissat_rephase(h);
      kis2_c0_emit(h, "REPHASE", 1, 0ULL);
    } else if (h->conflicts != last_reduce_cfl && h->conflicts > h->probe_limit) {
      h->fuel = h->fuel - 1ULL;
      kis2_c0_emit(h, "PROBE_BEGIN", 1, 0ULL);
      u64 sr = kissat_simplify(h, true, false);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
      kis2_c0_emit(h, "PROBE_END", 1, 0ULL);
    } else if (h->conflicts != last_reduce_cfl && h->conflicts >= h->elim_limit &&
               (h->num_irred + h->num_binary) > 0ULL &&
               kissat_has_elim_candidates(h)) {
      h->fuel = h->fuel - 1ULL;
      kis2_c0_emit(h, "ELIM_BEGIN", 1, 0ULL);
      u64 sr = kissat_simplify(h, false, true);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
      kis2_c0_emit(h, "ELIM_END", 1, 0ULL);
    } else {
      if (kissat_decide(h) == 0ULL) {
        h->stable = 0ULL;
        return (h->unassigned == 0ULL) ? 10ULL : 0ULL;
      }
      kis2_c0_emit(h, "DECIDE_END", 0, 0ULL);
    }
  }"""
    txt = _replace_once(txt, old_loop, new_loop, "c0 kissat_search loop")

    old_solve = """  u64 pp = kissat_preprocess(h);
  if (pp == 20ULL) { return 20ULL; }
  u64 r = 0ULL;
  if (pp == 10ULL) {
    r = 10ULL;
  } else if (pp != 0ULL) {
    h->rng_state = seed & 0xFFFFFFFFULL;
    r = kissat_search(h);
  }"""
    new_solve = """  u64 pp = kissat_preprocess(h);
  if (pp == 20ULL) { kis2_c0_emit(h, "SOLVE_END", 0, 20ULL); return 20ULL; }
  u64 r = 0ULL;
  if (pp == 10ULL) {
    r = 10ULL;
  } else if (pp != 0ULL) {
    h->rng_state = seed & 0xFFFFFFFFULL;
    r = kissat_search(h);
  }
  kis2_c0_emit(h, "SOLVE_END", 0, r);"""
    txt = _replace_once(txt, old_solve, new_solve, "c0 kissat_solve_bytes_seeded end")
    search_c.write_text(txt, encoding="utf-8")


def inject_c1_instrumentation(c1_src_dir: pathlib.Path) -> None:
    """Write `kis2_trace_c1.h` and instrument `search.c` inside `c1_src_dir`."""
    (c1_src_dir / "kis2_trace_c1.h").write_text(KIS2_C1_HEADER, encoding="utf-8")
    (c1_src_dir / "build.h").write_text(
        '#define VERSION "4.0.4"\n'
        '#define COMPILER "clang -O3"\n'
        '#define ID "0000000000000000000000000000000000000000"\n'
        '#define BUILD "kis2_ref"\n'
        '#define DIR "/tmp/kis2_diff"\n',
        encoding="utf-8",
    )
    search_c = c1_src_dir / "search.c"
    txt = search_c.read_text(encoding="utf-8")
    txt = _replace_once(
        txt,
        '#include "walk.h"\n',
        '#include "walk.h"\n#include "inlineframes.h"\n#include "inlineheap.h"\n#include "kis2_trace_c1.h"\n',
        "c1 search.c includes",
    )
    old_loop = """    start_search (solver);
    while (!res) {
      clause *conflict = kissat_search_propagate (solver);
      if (conflict)
        res = kissat_analyze (solver, conflict);
      else if (solver->iterating)
        iterate (solver);
      else if (!solver->unassigned)
        res = 10;
      else if (TERMINATED (search_terminated_1))
        break;
      else if (kissat_reducing (solver))
        res = kissat_reduce (solver);
      else if (kissat_switching_search_mode (solver))
        kissat_switch_search_mode (solver);
      else if (kissat_restarting (solver))
        kissat_restart (solver);
      else if (kissat_reordering (solver))
        kissat_reorder (solver);
      else if (kissat_rephasing (solver))
        kissat_rephase (solver);
      else if (kissat_probing (solver))
        res = kissat_probe (solver);
      else if (kissat_eliminating (solver))
        res = kissat_eliminate (solver);
      else if (conflict_limit_hit (solver))
        break;
      else if (decision_limit_hit (solver))
        break;
      else
        kissat_decide (solver);
    }
    stop_search (solver);"""

    new_loop = """    start_search (solver);
    kis2_c1_emit (solver, "SEARCH_START", 1, 0ULL);
    while (!res) {
      clause *conflict = kissat_search_propagate (solver);
      if (conflict) {
        res = kissat_analyze (solver, conflict);
        if (!res) kis2_c1_emit (solver, "ANALYZE_END", 0, 0ULL);
      } else if (solver->iterating)
        iterate (solver);
      else if (!solver->unassigned)
        res = 10;
      else if (TERMINATED (search_terminated_1))
        break;
      else if (kissat_reducing (solver)) {
        kis2_c1_emit (solver, "REDUCE_BEGIN", 1, 0ULL);
        res = kissat_reduce (solver);
        if (!res) kis2_c1_emit (solver, "REDUCE_END", 1, 0ULL);
      } else if (kissat_switching_search_mode (solver)) {
        kissat_switch_search_mode (solver);
        kis2_c1_emit (solver, "MODE_SWITCH", 1, 0ULL);
      } else if (kissat_restarting (solver)) {
        kissat_restart (solver);
        kis2_c1_emit (solver, "RESTART", 1, 0ULL);
      } else if (kissat_reordering (solver)) {
        kissat_reorder (solver);
        kis2_c1_emit (solver, "REORDER", 1, 0ULL);
      } else if (kissat_rephasing (solver)) {
        kissat_rephase (solver);
        kis2_c1_emit (solver, "REPHASE", 1, 0ULL);
      } else if (kissat_probing (solver)) {
        kis2_c1_emit (solver, "PROBE_BEGIN", 1, 0ULL);
        res = kissat_probe (solver);
        if (!res) kis2_c1_emit (solver, "PROBE_END", 1, 0ULL);
      } else if (kissat_eliminating (solver)) {
        kis2_c1_emit (solver, "ELIM_BEGIN", 1, 0ULL);
        res = kissat_eliminate (solver);
        if (!res) kis2_c1_emit (solver, "ELIM_END", 1, 0ULL);
      } else if (conflict_limit_hit (solver))
        break;
      else if (decision_limit_hit (solver))
        break;
      else {
        kissat_decide (solver);
        kis2_c1_emit (solver, "DECIDE_END", 0, 0ULL);
      }
    }
    stop_search (solver);"""
    txt = _replace_once(txt, old_loop, new_loop, "c1 kissat_search loop")
    txt = _replace_once(
        txt,
        "  report_search_result (solver, res);\n  return res;",
        '  kis2_c1_emit (solver, "SOLVE_END", 0, (uint64_t)res);\n'
        "  report_search_result (solver, res);\n  return res;",
        "c1 kissat_search return",
    )
    search_c.write_text(txt, encoding="utf-8")


def _compile_parallel(cmds: list[list[str]], jobs: int) -> None:
    def _run_one(cmd: list[str]) -> None:
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"Compile failed ({' '.join(cmd)}):\n{r.stderr}\n{r.stdout}")

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        list(ex.map(_run_one, cmds))


def prepare_and_build_solvers(
    work_dir: pathlib.Path,
    root: pathlib.Path = ROOT,
    ref_src_dir: pathlib.Path | None = None,
    c0_tu_overrides: dict[str, str] | None = None,
    jobs: int = 16,
) -> dict[str, pathlib.Path]:
    """Extract & compile instrumented C0-direct and upstream Kissat 4.0.4 in `work_dir`."""
    resolved_ref = resolve_ref_src_dir(str(ref_src_dir) if ref_src_dir else None)
    c0_src = work_dir / "c0_inst_src"
    c0_obj = work_dir / "c0_inst_obj"
    c1_src = work_dir / "c1_inst_src"
    c1_obj = work_dir / "c1_inst_obj"
    for d in (c0_src, c0_obj, c1_src, c1_obj):
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir(parents=True, exist_ok=True)

    subprocess.run(
        [
            sys.executable,
            "-B",
            str(root / "bench/kissat/extract_c0_direct.py"),
            "--target",
            "fidelity",
            "--split-dir",
            str(c0_src),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    if c0_tu_overrides:
        for fname, content in c0_tu_overrides.items():
            (c0_src / fname).write_text(content, encoding="utf-8")
    inject_c0_instrumentation(c0_src)

    for src_f in resolved_ref.iterdir():
        if src_f.is_file() and src_f.suffix in (".c", ".h"):
            dst_f = c1_src / src_f.name
            shutil.copyfile(src_f, dst_f)
            dst_f.chmod(0o644)
    inject_c1_instrumentation(c1_src)

    cc = shutil.which("clang") or shutil.which("gcc")
    if not cc:
        raise RuntimeError("Neither clang nor gcc found in PATH")

    c0_cmds: list[list[str]] = []
    c0_objs: list[str] = []
    for tu in sorted(c0_src.glob("src_*.c")):
        obj = c0_obj / f"{tu.stem}.o"
        c0_objs.append(str(obj))
        c0_cmds.append([
            cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing",
            "-Wno-unused-variable", "-Wno-unused-function",
            f"-I{root / 'LeanQbe/T/Frontend/C0'}", f"-I{c0_src}",
            "-c", str(tu), "-o", str(obj),
        ])
    main_obj = c0_obj / "bench_main.o"
    c0_cmds.append([
        cc, "-std=c99", "-O3", f"-I{root / 'test/kissat'}",
        "-c", str(root / "bench/kissat/bench_main.c"), "-o", str(main_obj),
    ])
    _compile_parallel(c0_cmds, jobs=jobs)
    c0_bin = work_dir / "bench_c0_trace"
    subprocess.run([cc, *c0_objs, str(main_obj), "-o", str(c0_bin)], check=True)

    c1_cmds: list[list[str]] = []
    c1_objs: list[str] = []
    for cu in sorted(c1_src.glob("*.c")):
        obj = c1_obj / f"{cu.stem}.o"
        c1_objs.append(str(obj))
        c1_cmds.append([
            cc, "-std=c11", "-O3", "-DNDEBUG", "-DMETRICS", "-DCOMPACT",
            "-Wno-unused-function", f"-I{c1_src}",
            "-c", str(cu), "-o", str(obj),
        ])
    _compile_parallel(c1_cmds, jobs=jobs)
    c1_bin = work_dir / "kissat_c1_trace"
    subprocess.run([cc, "-O3", *c1_objs, "-lm", "-o", str(c1_bin)], check=True)

    return {"c0_trace": c0_bin, "c1_trace": c1_bin}


INT_TRACE_FIELDS = {
    "seq", "cfl", "ticks", "vars", "active", "unass", "lvl", "trl", "prop", "unfl",
    "irred", "red", "bin", "stable", "red_cnt", "rst_cnt", "sw_cnt",
    "dec_lit", "lrn_lits", "q_srch", "q_last", "hp_top", "res", "hashed",
}


def parse_trace_line(line: str) -> dict[str, Any] | None:
    s = line.strip()
    if not s.startswith("KIS2\t"):
        return None
    rec: dict[str, Any] = {}
    for tok in s.split("\t")[1:]:
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if k in INT_TRACE_FIELDS:
            rec[k] = int(v)
        else:
            rec[k] = v
    return rec


def compare_trace_records(c1: dict[str, Any], c0: dict[str, Any]) -> list[dict[str, Any]]:
    """Return ordered list of field mismatches between one C1 and one C0 trace record."""
    diffs: list[dict[str, Any]] = []
    if c1.get("ev") == "SOLVE_END" and c0.get("ev") == "SOLVE_END":
        for k in ("ev", "res", "cfl", "ticks"):
            if c1.get(k) != c0.get(k):
                diffs.append({"field": k, "c1": c1.get(k), "c0": c0.get(k)})
        return diffs
    for k in SCALAR_COMPARE_KEYS:
        if c1.get(k) != c0.get(k):
            diffs.append({"field": k, "c1": c1.get(k), "c0": c0.get(k)})
    if c1.get("hashed") == 1 and c0.get("hashed") == 1:
        for hk in HASH_KEYS:
            if c1.get(hk) != c0.get(hk):
                diffs.append({"field": hk, "c1": c1.get(hk), "c0": c0.get(hk)})
    return diffs


def find_first_divergence(
    c1_lines: Iterable[str],
    c0_lines: Iterable[str],
) -> dict[str, Any]:
    """Stream-compare C1 and C0 trace lines and pinpoint the exact first divergence."""
    it1 = (r for ln in c1_lines for r in [parse_trace_line(ln)] if r is not None)
    it0 = (r for ln in c0_lines for r in [parse_trace_line(ln)] if r is not None)

    prev_c1: dict[str, Any] | None = None
    prev_c0: dict[str, Any] | None = None
    last_reduce_seq: int | None = None
    last_reduce_cfl: int | None = None
    matched = 0

    while True:
        r1 = next(it1, None)
        r0 = next(it0, None)
        if r1 is None and r0 is None:
            return {
                "lockstep": True,
                "matched_events": matched,
                "first_div_seq": None,
                "last_event": prev_c1,
            }
        if r1 is None or r0 is None:
            seq = (r1 or r0)["seq"]
            return {
                "lockstep": False,
                "matched_events": matched,
                "first_div_seq": seq,
                "reason": "premature_eof",
                "c1_event": r1,
                "c0_event": r0,
                "prev_c1_event": prev_c1,
                "prev_c0_event": prev_c0,
                "field_diffs": [{"field": "eof", "c1": r1 is None, "c0": r0 is None}],
                "last_reduce_seq": last_reduce_seq,
                "last_reduce_cfl": last_reduce_cfl,
            }
        diffs = compare_trace_records(r1, r0)
        if diffs:
            return {
                "lockstep": False,
                "matched_events": matched,
                "first_div_seq": r1["seq"],
                "reason": "state_or_event_mismatch",
                "c1_event": r1,
                "c0_event": r0,
                "prev_c1_event": prev_c1,
                "prev_c0_event": prev_c0,
                "field_diffs": diffs,
                "last_reduce_seq": last_reduce_seq,
                "last_reduce_cfl": last_reduce_cfl,
            }
        if r1.get("ev") in ("REDUCE_BEGIN", "REDUCE_END"):
            last_reduce_seq = r1["seq"]
            last_reduce_cfl = r1["cfl"]
        prev_c1 = r1
        prev_c0 = r0
        matched += 1


def diff_state_snapshots(c1_snap: dict[str, Any], c0_snap: dict[str, Any]) -> dict[str, Any]:
    """Compute element-level structural diffs between C1 and C0 JSON snapshots."""
    scalar_keys = (
        "ev", "res", "cfl", "ticks", "vars", "unass", "lvl", "trl", "prop", "unfl",
        "stable", "irred", "red", "bin", "elim_lim", "probe_lim", "red_lim",
    )
    scalar_diffs = {
        k: {"c1": c1_snap.get(k), "c0": c0_snap.get(k)}
        for k in scalar_keys
        if c1_snap.get(k) != c0_snap.get(k)
    }

    # Trail & frames
    t1, t0 = c1_snap.get("trail", []), c0_snap.get("trail", [])
    trail_diff = None
    if t1 != t0:
        idx = next((i for i in range(min(len(t1), len(t0))) if t1[i] != t0[i]), min(len(t1), len(t0)))
        trail_diff = {
            "c1_len": len(t1),
            "c0_len": len(t0),
            "first_idx": idx,
            "c1_at": t1[idx] if idx < len(t1) else None,
            "c0_at": t0[idx] if idx < len(t0) else None,
        }

    # Queue
    q1, q0 = c1_snap.get("queue", {}), c0_snap.get("queue", {})
    queue_diff = None
    if q1 != q0:
        o1, o0 = q1.get("order", []), q0.get("order", [])
        qidx = next((i for i in range(min(len(o1), len(o0))) if o1[i] != o0[i]), None)
        if qidx is None and len(o1) != len(o0):
            qidx = min(len(o1), len(o0))
        queue_diff = {
            "c1_meta": {k: q1.get(k) for k in ("first", "last", "stamp", "srch_idx", "srch_st")},
            "c0_meta": {k: q0.get(k) for k in ("first", "last", "stamp", "srch_idx", "srch_st")},
            "c1_len": len(o1),
            "c0_len": len(o0),
            "first_order_mismatch_idx": qidx,
            "c1_entry": o1[qidx] if (qidx is not None and qidx < len(o1)) else None,
            "c0_entry": o0[qidx] if (qidx is not None and qidx < len(o0)) else None,
        }

    # Heap
    hp1, hp0 = c1_snap.get("heap", {}), c0_snap.get("heap", {})
    heap_diff = None
    if hp1 != hp0:
        s1, s0 = hp1.get("stack", []), hp0.get("stack", [])
        hidx = next((i for i in range(min(len(s1), len(s0))) if s1[i] != s0[i]), None)
        if hidx is None and len(s1) != len(s0):
            hidx = min(len(s1), len(s0))
        sc1 = {x[0]: (x[1], x[2]) for x in hp1.get("scores", [])}
        sc0 = {x[0]: (x[1], x[2]) for x in hp0.get("scores", [])}
        first_sc_var = next((v for v in sorted(set(sc1) | set(sc0)) if sc1.get(v) != sc0.get(v)), None)
        heap_diff = {
            "c1_len": hp1.get("len"),
            "c0_len": hp0.get("len"),
            "c1_scinc": hp1.get("scinc"),
            "c0_scinc": hp0.get("scinc"),
            "first_stack_mismatch_idx": hidx,
            "c1_stack_at": s1[hidx] if (hidx is not None and hidx < len(s1)) else None,
            "c0_stack_at": s0[hidx] if (hidx is not None and hidx < len(s0)) else None,
            "first_score_or_pos_var": first_sc_var,
            "c1_var_score_pos": sc1.get(first_sc_var) if first_sc_var is not None else None,
            "c0_var_score_pos": sc0.get(first_sc_var) if first_sc_var is not None else None,
        }

    # Watches (binary watches vs ordered full watches)
    w1, w0 = c1_snap.get("watches", []), c0_snap.get("watches", [])
    wsize_diff_cnt = 0
    first_wsize_diff = None
    bin_watch_diff_cnt = 0
    first_bin_watch_diff = None
    ord_watch_diff_cnt = 0
    first_ord_watch_diff = None

    nlits = min(len(w1), len(w0))
    for lit in range(nlits):
        lw1, lw0 = w1[lit], w0[lit]
        if len(lw1) != len(lw0):
            wsize_diff_cnt += 1
            if first_wsize_diff is None:
                first_wsize_diff = {
                    "lit": lit,
                    "c1_entries": len(lw1),
                    "c0_entries": len(lw0),
                    "c1_head": lw1[:4],
                    "c0_head": lw0[:4],
                }
        bw1 = [x for x in lw1 if x.startswith("B:")]
        bw0 = [x for x in lw0 if x.startswith("B:")]
        if bw1 != bw0:
            bin_watch_diff_cnt += 1
            if first_bin_watch_diff is None:
                j = next((i for i in range(min(len(bw1), len(bw0))) if bw1[i] != bw0[i]), min(len(bw1), len(bw0)))
                first_bin_watch_diff = {
                    "lit": lit,
                    "idx": j,
                    "c1_bin_len": len(bw1),
                    "c0_bin_len": len(bw0),
                    "c1_entry": bw1[j] if j < len(bw1) else None,
                    "c0_entry": bw0[j] if j < len(bw0) else None,
                }
        if lw1 != lw0:
            ord_watch_diff_cnt += 1
            if first_ord_watch_diff is None:
                j = next((i for i in range(min(len(lw1), len(lw0))) if lw1[i] != lw0[i]), min(len(lw1), len(lw0)))
                first_ord_watch_diff = {
                    "lit": lit,
                    "idx": j,
                    "same_len": len(lw1) == len(lw0),
                    "c1_len": len(lw1),
                    "c0_len": len(lw0),
                    "c1_entry": lw1[j] if j < len(lw1) else None,
                    "c0_entry": lw0[j] if j < len(lw0) else None,
                }

    # Arena
    a1, a0 = c1_snap.get("arena", []), c0_snap.get("arena", [])
    arena_diff = None
    if a1 != a0:
        aidx = next((i for i in range(min(len(a1), len(a0))) if a1[i] != a0[i]), min(len(a1), len(a0)))
        arena_diff = {
            "c1_clauses": len(a1),
            "c0_clauses": len(a0),
            "first_clause_ord": aidx,
            "c1_clause": a1[aidx] if aidx < len(a1) else None,
            "c0_clause": a0[aidx] if aidx < len(a0) else None,
        }

    return {
        "scalar_diffs": scalar_diffs,
        "trail_diff": trail_diff,
        "queue_diff": queue_diff,
        "heap_diff": heap_diff,
        "watches_summary": {
            "c1_nlits": len(w1),
            "c0_nlits": len(w0),
            "wsize_diff_lits": wsize_diff_cnt,
            "bin_watch_diff_lits": bin_watch_diff_cnt,
            "ordered_watch_diff_lits": ord_watch_diff_cnt,
            "first_wsize_diff": first_wsize_diff,
            "first_bin_watch_diff": first_bin_watch_diff,
            "first_ordered_watch_diff": first_ord_watch_diff,
        },
        "arena_diff": arena_diff,
    }


def classify_divergence(
    div: dict[str, Any],
    snap_diff: dict[str, Any] | None = None,
) -> str:
    """Classify a first-divergence record into a concise root-cause bucket."""
    if div.get("lockstep"):
        return "LOCKSTEP"
    c1_ev = (div.get("c1_event") or {}).get("ev")
    c0_ev = (div.get("c0_event") or {}).get("ev")
    prev_ev = (div.get("prev_c1_event") or {}).get("ev")
    diff_fields = [d["field"] for d in div.get("field_diffs", [])]

    if c1_ev == "SOLVE_END" and c0_ev == "SOLVE_END":
        if diff_fields == ["cfl"]:
            return "FINAL_CONFLICT_COUNT_OFF_BY_ONE"
        return f"SOLVE_END_MISMATCH({','.join(diff_fields)})"
    if c1_ev != c0_ev:
        return f"CONTROL_FLOW_BRANCH_MISMATCH(c1={c1_ev},c0={c0_ev},after={prev_ev})"
    if c1_ev == "REDUCE_END":
        c1_v = (div.get("c1_event") or {}).get("vars")
        prev_v = (div.get("prev_c1_event") or {}).get("vars")
        compacting = (prev_v is not None and c1_v is not None and c1_v < prev_v) or (
            (div.get("c0_event") or {}).get("vars", 0) < (div.get("prev_c0_event") or {}).get("vars", 0)
        )
        kind = "COMPACTING_REDUCE_END" if compacting else "NONCOMPACT_REDUCE_END"
        return f"{kind}({','.join(diff_fields)})"
    if c1_ev in ("ELIM_END", "PROBE_END", "SEARCH_START"):
        return f"{c1_ev}_MISMATCH({','.join(diff_fields)})"
    if snap_diff:
        ws = snap_diff.get("watches_summary", {})
        if ws.get("ordered_watch_diff_lits", 0) > 0 and ws.get("wsize_diff_lits", 0) == 0:
            return f"{c1_ev}_ORDERED_WATCH_PERMUTATION({','.join(diff_fields)})"
    return f"{c1_ev}_MISMATCH({','.join(diff_fields)})"


def _load_snapshots_file(path: pathlib.Path) -> dict[int, dict[str, Any]]:
    out: dict[int, dict[str, Any]] = {}
    if not path.is_file():
        return out
    for ln in path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = ln.strip()
        if not s:
            continue
        obj = json.loads(s)
        out[int(obj["seq"])] = obj
    return out


def diagnose_cnf(
    cnf_path: pathlib.Path,
    bins: dict[str, pathlib.Path],
    max_events: int = DEFAULT_MAX_EVENTS,
    timeout_s: float = DEFAULT_TIMEOUT_S,
    work_bytes: int = DEFAULT_WORK_BYTES,
    fuel: int = DEFAULT_FUEL,
    deep_dump: bool = True,
) -> dict[str, Any]:
    """Run two-phase lockstep trace comparison on one CNF and return structured diagnosis."""
    c1_bin = str(bins["c1_trace"])
    c0_bin = str(bins["c0_trace"])

    env1 = {**os.environ, "KIS2_TRACE_OUT": "-", "KIS2_MAX_EVENTS": str(max_events)}
    env0 = {**os.environ, "KIS2_TRACE_OUT": "-", "KIS2_MAX_EVENTS": str(max_events)}

    t0 = time.perf_counter()
    p1 = subprocess.Popen(
        [c1_bin, "-q", "-n", str(cnf_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env1,
    )
    p0 = subprocess.Popen(
        [c0_bin, "--no-verify", str(work_bytes), str(fuel), str(cnf_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env0,
    )
    try:
        assert p1.stdout is not None and p0.stdout is not None
        div = find_first_divergence(p1.stdout, p0.stdout)
    finally:
        for p in (p1, p0):
            if p.poll() is None:
                p.terminate()
        for p in (p1, p0):
            try:
                p.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait(timeout=2.0)
            if p.stdout is not None:
                p.stdout.close()
            if p.stderr is not None:
                p.stderr.close()

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    div["cnf"] = cnf_path.name
    div["phase1_ms"] = round(elapsed_ms, 2)

    if div["lockstep"]:
        div["root_cause_class"] = "LOCKSTEP"
        return div

    seq = div["first_div_seq"]
    snap_diff_at: dict[str, Any] | None = None
    snap_diff_prev: dict[str, Any] | None = None

    if deep_dump and seq is not None and div.get("c1_event") and div.get("c0_event"):
        prev_seq = max(1, seq - 1)
        seqs_str = f"{prev_seq},{seq}" if prev_seq != seq else f"{seq}"
        with tempfile.TemporaryDirectory(prefix="kis2_snap_") as td:
            td_p = pathlib.Path(td)
            f1 = td_p / "c1_snap.jsonl"
            f0 = td_p / "c0_snap.jsonl"
            d_env1 = {
                **os.environ,
                "KIS2_DUMP_SEQS": seqs_str,
                "KIS2_DUMP_FILE": str(f1),
                "KIS2_MAX_EVENTS": str(seq + 2),
            }
            d_env0 = {
                **os.environ,
                "KIS2_DUMP_SEQS": seqs_str,
                "KIS2_DUMP_FILE": str(f0),
                "KIS2_MAX_EVENTS": str(seq + 2),
            }
            subprocess.run(
                [c1_bin, "-q", "-n", str(cnf_path)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=d_env1,
                timeout=timeout_s,
                check=False,
            )
            subprocess.run(
                [c0_bin, "--no-verify", str(work_bytes), str(fuel), str(cnf_path)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=d_env0,
                timeout=timeout_s,
                check=False,
            )
            snaps1 = _load_snapshots_file(f1)
            snaps0 = _load_snapshots_file(f0)
            if prev_seq != seq and prev_seq in snaps1 and prev_seq in snaps0:
                snap_diff_prev = diff_state_snapshots(snaps1[prev_seq], snaps0[prev_seq])
            if seq in snaps1 and seq in snaps0:
                snap_diff_at = diff_state_snapshots(snaps1[seq], snaps0[seq])

    div["snapshot_diff_prev"] = snap_diff_prev
    div["snapshot_diff_at"] = snap_diff_at
    div["root_cause_class"] = classify_divergence(div, snap_diff_at)
    return div


def format_diagnosis_markdown(results: list[dict[str, Any]]) -> str:
    lockstep_cnt = sum(1 for r in results if r.get("lockstep"))
    lines = [
        "# Kissat Lockstep State-Diff Report (`C0-direct` vs Upstream Kissat 4.0.4)",
        "",
        f"- **CNFs Diagnosed:** `{len(results)}` (`{lockstep_cnt}` lockstep, `{len(results) - lockstep_cnt}` diverged)",
        "",
        "| CNF | Root-Cause Class | First Div Seq | Event (C1 / C0) | Conflict (C1 / C0) | Ticks (C1 / C0) | First Field Diffs |",
        "|---|---|---:|---|---|---|---|",
    ]
    for r in results:
        if r.get("lockstep"):
            last = r.get("last_event") or {}
            lines.append(
                f"| `{r['cnf']}` | `LOCKSTEP` | - | `{last.get('ev', '-')}` | "
                f"`{last.get('cfl', '-')}` | `{last.get('ticks', '-')}` | none ({r['matched_events']} events) |"
            )
            continue
        e1 = r.get("c1_event") or {}
        e0 = r.get("c0_event") or {}
        fstr = ", ".join(
            f"`{d['field']}`:{d['c1']}!={d['c0']}" for d in r.get("field_diffs", [])[:4]
        )
        lines.append(
            f"| `{r['cnf']}` | `{r.get('root_cause_class')}` | `{r.get('first_div_seq')}` | "
            f"`{e1.get('ev')}` / `{e0.get('ev')}` | `{e1.get('cfl')}` / `{e0.get('cfl')}` | "
            f"`{e1.get('ticks')}` / `{e0.get('ticks')}` | {fstr} |"
        )

    diverged = [r for r in results if not r.get("lockstep")]
    if diverged:
        lines += ["", "## Detailed Element-Level Pinpoints", ""]
        for r in diverged:
            lines.append(f"### `{r['cnf']}` — `{r.get('root_cause_class')}` (seq `{r.get('first_div_seq')}`)")
            sd = r.get("snapshot_diff_at")
            if sd:
                if sd.get("scalar_diffs"):
                    lines.append(f"- **Scalar diffs:** `{json.dumps(sd['scalar_diffs'])}`")
                if sd.get("trail_diff"):
                    lines.append(f"- **Trail diff:** `{json.dumps(sd['trail_diff'])}`")
                if sd.get("queue_diff"):
                    lines.append(f"- **Queue diff:** `{json.dumps(sd['queue_diff'])}`")
                if sd.get("heap_diff"):
                    lines.append(f"- **Heap diff:** `{json.dumps(sd['heap_diff'])}`")
                ws = sd.get("watches_summary") or {}
                if ws.get("ordered_watch_diff_lits") or ws.get("wsize_diff_lits"):
                    lines.append(f"- **Watches summary:** `{json.dumps(ws)}`")
                if sd.get("arena_diff"):
                    lines.append(f"- **Arena diff:** `{json.dumps(sd['arena_diff'])}`")
            sdp = r.get("snapshot_diff_prev")
            if sdp:
                prev_ws = sdp.get("watches_summary") or {}
                has_prev_diff = bool(
                    sdp.get("scalar_diffs")
                    or sdp.get("trail_diff")
                    or sdp.get("queue_diff")
                    or sdp.get("heap_diff")
                    or prev_ws.get("ordered_watch_diff_lits")
                    or sdp.get("arena_diff")
                )
                lines.append(f"- **Pre-event (`seq-1`) already had hidden state diff?:** `{has_prev_diff}`")
                if has_prev_diff:
                    lines.append(f"  - `seq-1` summary: `{json.dumps({k: v for k, v in sdp.items() if v})}`")
            lines.append("")
    return "\n".join(lines)


def _resolve_target_cnfs(args: argparse.Namespace, work_dir: pathlib.Path) -> list[pathlib.Path]:
    if args.cnf:
        return [pathlib.Path(c) for c in args.cnf]

    sys.path.insert(0, str(ROOT / "bench/kissat"))
    import check_lockstep_table as clt  # noqa: E402

    suite_dir = work_dir / "suite_cache" / re.sub(r"[^A-Za-z0-9_.-]", "_", args.suite)
    if not suite_dir.is_dir() or not list(suite_dir.glob("*.cnf")):
        cnf_dir, cnf_names = clt.resolve_suite_cnfs(args.suite, suite_dir)
    else:
        cnf_dir = suite_dir / "suite_107" if (suite_dir / "suite_107").is_dir() else suite_dir
        if not list(cnf_dir.glob("*.cnf")):
            cnf_dir, cnf_names = clt.resolve_suite_cnfs(args.suite, suite_dir)
        else:
            cnf_names = sorted(p.name for p in cnf_dir.glob("*.cnf"))

    kept, _ = clt.deduplicate_cnfs(cnf_names, cnf_dir=cnf_dir, enabled=True)
    if args.only_diverged_from:
        ledger = json.loads(pathlib.Path(args.only_diverged_from).read_text(encoding="utf-8"))
        want = {
            r["cnf"]
            for r in ledger.get("non_lockstep", [])
            if r.get("reason") != "both_unsolved"
        }
        kept = [c for c in kept if c in want]
    return [cnf_dir / c for c in kept]


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Pinpoint exact lockstep divergences between C0-direct Kissat and upstream Kissat 4.0.4."
    )
    ap.add_argument("--work-dir", default=str(DEFAULT_WORK_DIR), help="Scratch build/trace directory")
    ap.add_argument("--ref-src-dir", default=None, help="Upstream Kissat 4.0.4 src/ directory")
    ap.add_argument("--suite", default="107", help="Suite ('107', '42', or directory) when --cnf is omitted")
    ap.add_argument("--cnf", action="append", default=[], help="Specific CNF path(s) to diagnose")
    ap.add_argument(
        "--only-diverged-from",
        default=None,
        help="Filter suite to non-lockstep CNFs from a check_lockstep_table.py JSON ledger",
    )
    ap.add_argument("--c0-override-dir", default=None, help="Optional dir of modified src_*.c TUs to overlay")
    ap.add_argument("--reuse-bins", action="store_true", help="Reuse already-built trace binaries in --work-dir")
    ap.add_argument("--max-events", type=int, default=DEFAULT_MAX_EVENTS)
    ap.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S)
    ap.add_argument("--work-bytes", type=int, default=DEFAULT_WORK_BYTES)
    ap.add_argument("--fuel", type=int, default=DEFAULT_FUEL)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--no-deep-dump", action="store_true")
    ap.add_argument("--out-json", default=None)
    ap.add_argument("--out-md", default=None)
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    work_dir = pathlib.Path(args.work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)

    overrides: dict[str, str] = {}
    if args.c0_override_dir:
        ov_dir = pathlib.Path(args.c0_override_dir)
        for p in sorted(ov_dir.glob("*.c")):
            overrides[p.name] = p.read_text(encoding="utf-8")

    c0_trace = work_dir / "bench_c0_trace"
    c1_trace = work_dir / "kissat_c1_trace"
    if args.reuse_bins and c0_trace.is_file() and c1_trace.is_file() and not overrides:
        bins = {"c0_trace": c0_trace, "c1_trace": c1_trace}
    else:
        bins = prepare_and_build_solvers(
            work_dir=work_dir,
            root=ROOT,
            ref_src_dir=pathlib.Path(args.ref_src_dir) if args.ref_src_dir else None,
            c0_tu_overrides=overrides or None,
            jobs=max(1, args.jobs),
        )

    cnf_paths = _resolve_target_cnfs(args, work_dir)
    results: list[dict[str, Any]] = []

    def _diag_one(p: pathlib.Path) -> dict[str, Any]:
        return diagnose_cnf(
            cnf_path=p,
            bins=bins,
            max_events=args.max_events,
            timeout_s=args.timeout,
            work_bytes=args.work_bytes,
            fuel=args.fuel,
            deep_dump=not args.no_deep_dump,
        )

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(args.jobs, len(cnf_paths)))) as ex:
        results = list(ex.map(_diag_one, cnf_paths))

    md = format_diagnosis_markdown(results)
    payload = {
        "work_dir": str(work_dir),
        "total_cnfs": len(results),
        "lockstep_cnfs": sum(1 for r in results if r.get("lockstep")),
        "diverged_cnfs": sum(1 for r in results if not r.get("lockstep")),
        "results": results,
    }
    if args.out_json:
        out_j = pathlib.Path(args.out_json)
        out_j.parent.mkdir(parents=True, exist_ok=True)
        out_j.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if args.out_md:
        out_m = pathlib.Path(args.out_md)
        out_m.parent.mkdir(parents=True, exist_ok=True)
        out_m.write_text(md + "\n", encoding="utf-8")

    print(md)
    return 0


if __name__ == "__main__":
    sys.exit(main())
