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
# Kissat C0 Probing Orchestrator (`Src/Probe.lean`)

Mirrors upstream `kissat/src/probe.c` (`2` live functions, DAG level `L6`):
- `kissat_probe_delta_ticks` (R4: `kissat_probe_delta_ticks`)
- `kissat_probe` (R4: `kissat_probe`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Probe

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! probe "#include \"kissat_internal.h\"

extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_to_u64(u64 a);
extern u64 kissat_nlogpown(u64 count, u64 exponent);
extern u64 kissat_scale_delta_probe(FullHdr *h, u64 delta);
extern u64 kissat_ext_get64(FullHdr *h, u64 idx);
extern bool kissat_delaying(FullHdr *h, u64 id);
extern void kissat_bump_delay(FullHdr *h, u64 id);
extern void kissat_reduce_delay(FullHdr *h, u64 id);
extern u64 kissat_get_watermark(FullHdr *h, u64 kind);
extern void kissat_set_watermark(FullHdr *h, u64 kind, u64 val);
extern void kissat_classify(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern u64 kissat_vivify(FullHdr *h);
extern u64 kissat_binary_clauses_backbone(FullHdr *h, u64 tick_lim);
extern u64 kissat_transitive_reduction(FullHdr *h, u64 tick_lim);
extern u64 kissat_substitute(FullHdr *h);
extern bool kissat_enter_dense_mode_extended(FullHdr *h, bool connect_large);
extern bool kissat_enter_dense_mode_cong(FullHdr *h);
extern bool kissat_enter_dense_mode(FullHdr *h);
extern u64 kissat_resume_sparse_nosort(FullHdr *h);
extern u64 kissat_congruence(FullHdr *h, u64 tick_lim);
extern u64 kissat_sweep(FullHdr *h, u64 budget, u64 tick_lim);
extern u64 kissat_factor(FullHdr *h, u64 budget);

u64 kissat_probe_delta_ticks(FullHdr *h, bool initial) {
  if (initial) { return 10000000ULL; }
  u64 last_p = kissat_get_watermark(h, M6_WM_PROBE_TICKS);
  u64 raw = (h->search_ticks > last_p) ? (h->search_ticks - last_p) : 0ULL;
  return (raw > 10000000ULL) ? raw : 10000000ULL;
}

u64 kissat_probe(FullHdr *h, bool initial) {
  u64 saved_prob = h->probing;
  h->probing = 1ULL;
  if (h->cur_level != 0ULL || h->unflushed > 0ULL || h->propagated < h->trail_end) {
    u64 fr0 = kissat_flush_trail(h);
    if (fr0 == 20ULL) { h->probing = saved_prob; return 20ULL; }
  }
  u64 dticks = kissat_probe_delta_ticks(h, initial);
  h->probings = h->probings + 1ULL;
  if (initial) {
    bool subst_at_end = true;
    if (!kissat_delaying(h, M6_DELAY_CONGRUENCE)) {
      if (kissat_enter_dense_mode_cong(h)) {
        u64 cb = h->cong_cnt;
        if (kissat_congruence(h, 0xFFFFFFFFFFFFFFFFULL) == 20ULL) {
          kissat_resume_sparse_nosort(h);
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
        u64 ca = h->cong_cnt;
        if (ca > cb && (ca - cb) * 1000ULL >= h->unassigned) {
          kissat_reduce_delay(h, M6_DELAY_CONGRUENCE);
        } else {
          kissat_bump_delay(h, M6_DELAY_CONGRUENCE);
        }
        if (kissat_resume_sparse_nosort(h) == 20ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
        if (ca > cb) {
          subst_at_end = false;
          ((u32 *)h->glue_used)[34] = 1u;
          if (kissat_substitute(h) == 20ULL) {
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
        }
      } else if (h->inconsistent != 0ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
    }
    if (kissat_binary_clauses_backbone(h, dticks / 50ULL) == 20ULL) {
      h->probing = saved_prob;
      kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
      return 20ULL;
    }
    if (!kissat_delaying(h, M6_DELAY_SWEEP)) {
      if (kissat_enter_dense_mode(h)) {
        u32 *gu_sw = (u32 *)h->glue_used;
        gu_sw[SWP_GU_SWEPT] = 0u;
        u64 sb = h->sweep_cnt;
        if (kissat_sweep(h, h->cur_vars, dticks / 10ULL) == 20ULL) {
          kissat_resume_sparse_nosort(h);
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
        u64 sa = h->sweep_cnt;
        u64 swept = (u64)gu_sw[SWP_GU_SWEPT];
        if (sa > sb && swept > 0ULL && (sa - sb) * 1000ULL >= swept) {
          kissat_reduce_delay(h, M6_DELAY_SWEEP);
        } else {
          kissat_bump_delay(h, M6_DELAY_SWEEP);
        }
        if (kissat_resume_sparse_nosort(h) == 20ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
        if (sa > sb) {
          subst_at_end = false;
          ((u32 *)h->glue_used)[34] = 1u;
          if (kissat_substitute(h) == 20ULL) {
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
        }
      } else if (h->inconsistent != 0ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
    }
    if (subst_at_end && kissat_substitute(h) == 20ULL) {
      h->probing = saved_prob;
      kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
      return 20ULL;
    }
    u64 fr = 1ULL; u64 fp = 10ULL; u64 fa = h->unassigned / 10ULL;
    while (fa >= fp && fr < 19ULL) { fr = fr + 1ULL; fp = fp * 10ULL; }
    u64 fe4 = (h->eliminations > (~0ULL) - 4ULL) ? (~0ULL) : (h->eliminations + 4ULL);
    if (h->unassigned > 0ULL &&
        fr <= fe4 && (kissat_ext_get64(h, FCT_GU_MARKED) > kissat_ext_get64(h, FCT_GU_LAST))) {
      if (kissat_enter_dense_mode_extended(h, false)) {
        u64 wm1__ = kissat_get_watermark(h, 1ULL);
        u64 nfact = (wm1__ & 0xFFFFFFFFULL) + 1ULL;
        kissat_set_watermark(h, 1ULL, (wm1__ & (~0xFFFFFFFFULL)) | (nfact & 0xFFFFFFFFULL));
        u64 fbud = (nfact <= 1ULL) ? 700000000ULL : (dticks / 20ULL);
        kissat_factor(h, fbud);
        if (kissat_resume_sparse_nosort(h) == 20ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
      } else if (h->inconsistent != 0ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
    }
  } else {
    u64 round = 0ULL;
    while (round < 2ULL) {
      u32 *fl_a = (u32 *)h->flags;
      u64 before_act = 0ULL;
      u64 ai = 0ULL;
      while (ai < h->cur_vars) {
        if ((fl_a[ai] & 1u) != 0u) { before_act = before_act + 1ULL; }
        ai = ai + 1ULL;
      }
      if (!kissat_delaying(h, M6_DELAY_CONGRUENCE)) {
        if (kissat_enter_dense_mode_cong(h)) {
          u64 cb = h->cong_cnt;
          if (kissat_congruence(h, 0xFFFFFFFFFFFFFFFFULL) == 20ULL) {
            kissat_resume_sparse_nosort(h);
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
          u64 ca = h->cong_cnt;
          if (ca > cb && (ca - cb) * 1000ULL >= h->unassigned) {
            kissat_reduce_delay(h, M6_DELAY_CONGRUENCE);
          } else {
            kissat_bump_delay(h, M6_DELAY_CONGRUENCE);
          }
          if (kissat_resume_sparse_nosort(h) == 20ULL) {
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
        } else if (h->inconsistent != 0ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
      }
      if (kissat_substitute(h) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      if (kissat_binary_clauses_backbone(h, dticks / 50ULL) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      if (kissat_vivify(h) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      if (!kissat_delaying(h, M6_DELAY_SWEEP)) {
        if (kissat_enter_dense_mode(h)) {
          u32 *gu_sw = (u32 *)h->glue_used;
          gu_sw[SWP_GU_SWEPT] = 0u;
          u64 sb = h->sweep_cnt;
          if (kissat_sweep(h, h->cur_vars, dticks / 10ULL) == 20ULL) {
            kissat_resume_sparse_nosort(h);
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
          u64 swept = (u64)gu_sw[SWP_GU_SWEPT];
          if (h->sweep_cnt > sb && swept > 0ULL && (h->sweep_cnt - sb) * 1000ULL >= swept) {
            kissat_reduce_delay(h, M6_DELAY_SWEEP);
          } else {
            kissat_bump_delay(h, M6_DELAY_SWEEP);
          }
          if (kissat_resume_sparse_nosort(h) == 20ULL) {
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
        } else if (h->inconsistent != 0ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
      }
      if (kissat_substitute(h) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      u64 tr_lim = dticks / 50ULL;
      if (kissat_transitive_reduction(h, tr_lim) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      if (kissat_binary_clauses_backbone(h, dticks / 50ULL) == 20ULL) {
        h->probing = saved_prob;
        kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
        return 20ULL;
      }
      u64 fr = 1ULL; u64 fp = 10ULL; u64 fa = h->unassigned / 10ULL;
      while (fa >= fp && fr < 19ULL) { fr = fr + 1ULL; fp = fp * 10ULL; }
      u64 fe4 = (h->eliminations > (~0ULL) - 4ULL) ? (~0ULL) : (h->eliminations + 4ULL);
      if (h->unassigned > 0ULL &&
          fr <= fe4 && (kissat_ext_get64(h, FCT_GU_MARKED) > kissat_ext_get64(h, FCT_GU_LAST))) {
        if (kissat_enter_dense_mode_extended(h, false)) {
          u64 wm1__ = kissat_get_watermark(h, 1ULL);
          u64 nfact = (wm1__ & 0xFFFFFFFFULL) + 1ULL;
          kissat_set_watermark(h, 1ULL, (wm1__ & (~0xFFFFFFFFULL)) | (nfact & 0xFFFFFFFFULL));
          u64 fbud = (nfact <= 1ULL) ? 700000000ULL : (dticks / 20ULL);
          kissat_factor(h, fbud);
          if (kissat_resume_sparse_nosort(h) == 20ULL) {
            h->probing = saved_prob;
            kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
            return 20ULL;
          }
        } else if (h->inconsistent != 0ULL) {
          h->probing = saved_prob;
          kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
          return 20ULL;
        }
      }
      fl_a = (u32 *)h->flags;
      u64 after_act = 0ULL;
      ai = 0ULL;
      while (ai < h->cur_vars) {
        if ((fl_a[ai] & 1u) != 0u) { after_act = after_act + 1ULL; }
        ai = ai + 1ULL;
      }
      if (before_act == after_act) { break; }
      round = round + 1ULL;
    }
  }
  if (h->inconsistent == 0ULL && h->oom == 0ULL && (h->cur_level != 0ULL || h->unflushed > 0ULL)) {
    if (kissat_flush_trail(h) == 20ULL) {
      h->probing = saved_prob;
      kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
      return 20ULL;
    }
  }
  kissat_classify(h);
  if (!initial) {
    u64 nlogp = f64u_mul(0x4059000000000000ULL, kissat_nlogpown(h->probings, 1ULL));
    h->probe_limit = h->conflicts + kissat_scale_delta_probe(h, f64u_to_u64(nlogp));
  }
  h->probing = saved_prob;
  kissat_set_watermark(h, M6_WM_PROBE_TICKS, h->search_ticks);
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Probe
