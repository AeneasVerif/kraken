/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
meta import LeanQbe.T.Examples.Kissat.Src.Header

/-!
# Kissat C0 Extended Header Tiers, Delays, Watermarks & Decision Rate (`Src/Tiers.lean`)

Mirrors upstream `kissat/src/tiers.c` (`18` live functions, DAG level `L0`):
- `kissat_tiers_init` (R4: `kissat_tiers_init`)
- `kissat_tiers_ensure_init` (R4: `kissat_tiers_ensure_init`)
- `kissat_add_ticks`
- `kissat_sync_tier_limits` (R4: `kissat_sync_tier_limits`)
- `kissat_compute_tier_limits_mode` (R4: `kissat_compute_tier_limits_mode`)
- `kissat_compute_and_set_tier_limits` (R4: `kissat_compute_and_set_tier_limits`)
- `kissat_update_tier_limits` (R4: `kissat_update_tier_limits`)
- `kissat_record_glue_used` (R4: `kissat_record_glue_used`)
- `kissat_get_tier1_limit` (R4: `kissat_get_tier1_limit`)
- `kissat_get_tier2_limit` (R4: `kissat_get_tier2_limit`)
- `kissat_delaying` (R4: `kissat_delaying`)
- `kissat_bump_delay` (R4: `kissat_bump_delay`)
- `kissat_reduce_delay` (R4: `kissat_reduce_delay`)
- `kissat_get_watermark` (R4: `kissat_get_watermark`)
- `kissat_set_watermark` (R4: `kissat_set_watermark`)
- `kissat_decision_rate_init` (R4: `kissat_decision_rate_init`)
- `kissat_decision_rate_update` (R4: `kissat_decision_rate_update`)
- `kissat_decision_rate_allow` (R4: `kissat_decision_rate_allow`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! tiers "
#include \"kissat_internal.h\"

extern u64 f64u_to_u64(u64 a);
extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_from_u64(u64 x);
extern u64 f64u_add(u64 a, u64 b);
extern u64 f64u_sub(u64 a, u64 b);
extern u64 f64u_div(u64 a, u64 b);

void kissat_tiers_init(FullHdr *h) {
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 i = 0ULL;
  while (i < M6_EXT_WORDS) {
    e[i] = 0ULL;
    i = i + 1ULL;
  }
  u64 sw = h->switched & 127ULL;
  e[M6W_DR_STATE] = (1ULL << 63) | (sw << 56);
  e[M6W_DR_SE] = 0x3FF0000000000000ULL;
  e[M6W_DR_SE + 1ULL] = 0x3FF0000000000000ULL;
  e[M6W_TIER1] = 2ULL;
  e[M6W_TIER1 + 1ULL] = 2ULL;
  e[M6W_TIER2] = 6ULL;
  e[M6W_TIER2 + 1ULL] = 6ULL;
  e[M6W_GLUE_INTV] = 2ULL;
  e[M6W_WM_BASE] = 0ULL;
  e[M6W_WM_BASE + 1ULL] = 0ULL;
  e[M6W_MAGIC] = M6_HDR_MAGIC;
}

void kissat_tiers_ensure_init(FullHdr *h) {
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  if (e[M6W_MAGIC] != M6_HDR_MAGIC) {
    kissat_tiers_init(h);
  }
}

void kissat_add_ticks(FullHdr *h, u64 ticks) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  if (h->probing != 0ULL) {
    e[M6W_WM_BASE + M6_WM_PROBING_TICKS] = e[M6W_WM_BASE + M6_WM_PROBING_TICKS] + ticks;
    return;
  }
  h->search_ticks = h->search_ticks + ticks;
  u64 mk = (h->stable != 0ULL) ? M6_WM_STABLE_TICKS : M6_WM_FOCUSED_TICKS;
  e[M6W_WM_BASE + mk] = e[M6W_WM_BASE + mk] + ticks;
}

void kissat_sync_tier_limits(FullHdr *h) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  // -- suspected bug: (upstream internal.h:250-257 UPBUG-02) hardcodes tier1[0] + tier2[1]
  // ignoring h->stable (#if 0 upstream); kept after EXP-1 ablation regressed -5 solves.
  u64 t1 = e[M6W_TIER1];
  u64 t2 = e[M6W_TIER2 + 1ULL];
  if (t2 < t1) { t2 = t1; }
  h->tier1 = t1;
  h->tier2 = t2;
}

void kissat_compute_tier_limits_mode(FullHdr *h, u64 st) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 mode = (st != 0ULL) ? 1ULL : 0ULL;
  u64 base = (mode == 0ULL) ? M6W_USED0 : M6W_USED1;
  u64 total = 0ULL;
  u64 g = 0ULL;
  while (g < M6_GLUE_BINS) {
    u64 u = e[base + g];
    if (total <= 0xFFFFFFFFFFFFFFFFULL - u) { total = total + u; }
    else { total = 0xFFFFFFFFFFFFFFFFULL; }
    g = g + 1ULL;
  }
  e[M6W_TOTAL_USED + mode] = total;
  u64 t1 = 2ULL; u64 t2 = 6ULL;
  if (total > 0ULL) {
    u64 lim1 = total >> 1;
    u64 lim2 = f64u_to_u64(f64u_mul(f64u_from_u64(total), 0x3FECCCCCCCCCCCCDULL));
    u64 acc = 0ULL; bool got1 = false; bool got2 = false;
    g = 0ULL;
    while (g < M6_GLUE_BINS) {
      u64 u = e[base + g];
      if (acc <= 0xFFFFFFFFFFFFFFFFULL - u) { acc = acc + u; }
      else { acc = 0xFFFFFFFFFFFFFFFFULL; }
      if (!got1 && acc >= lim1) { t1 = g; got1 = true; }
      if (!got2 && acc >= lim2) { t2 = g; got2 = true; break; }
      g = g + 1ULL;
    }
    if (!got1) { t1 = 2ULL; t2 = 6ULL; }
    else if (!got2) { t2 = t1; }
  }
  if (t2 < t1) { t2 = t1; }
  e[M6W_TIER1 + mode] = t1;
  e[M6W_TIER2 + mode] = t2;
  kissat_sync_tier_limits(h);
}

void kissat_compute_and_set_tier_limits(FullHdr *h) {
  kissat_compute_tier_limits_mode(h, (h->stable != 0ULL) ? 1ULL : 0ULL);
}

void kissat_update_tier_limits(FullHdr *h) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 next_c = e[M6W_GLUE_NEXT];
  if (h->conflicts > next_c) {
    kissat_compute_and_set_tier_limits(h);
    u64 iv = e[M6W_GLUE_INTV];
    if (iv == 0ULL) { iv = 2ULL; }
    else if (iv < M6_GLUE_INTERVAL_MAX) { iv = iv << 1; }
    e[M6W_GLUE_INTV] = iv;
    e[M6W_GLUE_NEXT] = h->conflicts + iv;
  }
}

void kissat_record_glue_used(FullHdr *h, u64 glue) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 st = (h->stable != 0ULL) ? 1ULL : 0ULL;
  u64 gi = (glue >= M6_GLUE_BINS) ? (M6_GLUE_BINS - 1ULL) : glue;
  u64 base = (st == 0ULL) ? M6W_USED0 : M6W_USED1;
  u64 u = e[base + gi];
  if (u < 0xFFFFFFFFFFFFFFFFULL) { e[base + gi] = u + 1ULL; }
  u64 tu = e[M6W_TOTAL_USED + st];
  if (tu < 0xFFFFFFFFFFFFFFFFULL) { e[M6W_TOTAL_USED + st] = tu + 1ULL; }
}

u64 kissat_get_tier1_limit(FullHdr *h, bool vivify_mode) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 st = vivify_mode ? 0ULL : ((h->stable != 0ULL) ? 1ULL : 0ULL);
  return e[M6W_TIER1 + st];
}

u64 kissat_get_tier2_limit(FullHdr *h, bool vivify_mode) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 t1 = e[M6W_TIER1];
  u64 st = vivify_mode ? 0ULL : 1ULL;
  u64 t2 = e[M6W_TIER2 + st];
  return (t2 < t1) ? t1 : t2;
}

bool kissat_delaying(FullHdr *h, u64 id) {
  if (id >= 4ULL) { return false; }
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 cnt = e[M6W_DELAY_CNT + id];
  if (cnt > 0ULL) {
    e[M6W_DELAY_CNT + id] = cnt - 1ULL;
    return true;
  }
  return false;
}

void kissat_bump_delay(FullHdr *h, u64 id) {
  if (id >= 4ULL) { return; }
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 cur = e[M6W_DELAY_CUR + id];
  if (cur < 0xFFFFFFFFULL) { cur = cur + 1ULL; }
  e[M6W_DELAY_CUR + id] = cur;
  e[M6W_DELAY_CNT + id] = cur;
}

void kissat_reduce_delay(FullHdr *h, u64 id) {
  if (id >= 4ULL) { return; }
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 cur = e[M6W_DELAY_CUR + id] >> 1;
  e[M6W_DELAY_CUR + id] = cur;
  e[M6W_DELAY_CNT + id] = cur;
}

u64 kissat_get_watermark(FullHdr *h, u64 kind) {
  if (kind >= 8ULL) { return 0ULL; }
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  return e[M6W_WM_BASE + kind];
}

void kissat_set_watermark(FullHdr *h, u64 kind, u64 val) {
  if (kind >= 8ULL) { return; }
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  e[M6W_WM_BASE + kind] = val;
}

void kissat_decision_rate_init(FullHdr *h) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  if ((e[M6W_DR_STATE] >> 63) != 0ULL) { return; }
  u64 sw = h->switched & 127ULL;
  e[M6W_DR_STATE] = (1ULL << 63) | (sw << 56);
  e[M6W_DR_PREV] = 0ULL;
  e[M6W_DR_PREV + 1ULL] = 0ULL;
  e[M6W_DR_SB] = 0ULL;
  e[M6W_DR_SB + 1ULL] = 0ULL;
  e[M6W_DR_SE] = 0x3FF0000000000000ULL;
  e[M6W_DR_SE + 1ULL] = 0x3FF0000000000000ULL;
}

void kissat_decision_rate_update(FullHdr *h) {
  kissat_decision_rate_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  u64 st = e[M6W_DR_STATE];
  u64 mask56 = (1ULL << 56) - 1ULL;
  u64 cur = st & mask56;
  u64 last_sw = (st >> 56) & 127ULL;
  u64 cur_sw = h->switched & 127ULL;
  u64 mode = (h->stable != 0ULL) ? 1ULL : 0ULL;
  // -- local bugfix: (ablate P0-6) update dr_prev immediately instead of returning early.
  if (cur_sw != last_sw) {
    e[M6W_DR_STATE] = (1ULL << 63) | (cur_sw << 56) | cur;
  }
  u64 prev = e[M6W_DR_PREV + mode];
  e[M6W_DR_PREV + mode] = cur;
  u64 d = (cur >= prev) ? (cur - prev) : 0ULL;
  u64 y = f64u_from_u64(d);
  u64 sb = e[M6W_DR_SB + mode];
  u64 se = e[M6W_DR_SE + mode];
  u64 alpha = 0x3EE4F8B588E368F1ULL;
  u64 beta  = 0x3FEFFFEB074A771DULL;
  if (y >= sb) {
    sb = f64u_add(sb, f64u_mul(alpha, f64u_sub(y, sb)));
  } else {
    sb = f64u_sub(sb, f64u_mul(alpha, f64u_sub(sb, y)));
  }
  if (se != 0ULL) {
    u64 nse = f64u_mul(se, beta);
    se = (nse == se) ? 0ULL : nse;
  }
  e[M6W_DR_SB + mode] = sb;
  e[M6W_DR_SE + mode] = se;
}

bool kissat_decision_rate_allow(FullHdr *h) {
  kissat_tiers_ensure_init(h);
  u64 *e = (u64 *)((u64)h - M6_EXT_BYTES);
  if ((e[M6W_DR_STATE] >> 63) == 0ULL) { return true; }
  u64 mode = (h->stable != 0ULL) ? 1ULL : 0ULL;
  u64 sb = e[M6W_DR_SB + mode];
  u64 se = e[M6W_DR_SE + mode];
  u64 val = sb;
  if (se != 0ULL) {
    u64 div = f64u_sub(0x3FF0000000000000ULL, se);
    if (div == 0ULL) { return true; }
    val = f64u_div(sb, div);
  }
  return val < 0x4024000000000000ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Tiers
