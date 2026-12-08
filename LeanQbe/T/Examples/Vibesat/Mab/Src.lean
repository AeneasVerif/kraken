/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Verified `Kissat-MAB` UCB1 Multi-Armed Bandit Heuristic Selector (`Vibesat.Mab.Src`)

Pure-C0 UCB1 multi-armed bandit heuristic selector (`6` functions, `<= 6` ABI params):
- `vibesat_mab_ilog2`: exact floor base-2 logarithm on `u64`.
- `vibesat_mab_isqrt`: exact floor integer square root on `u64` (digit-by-digit, overflow-free).
- `vibesat_mab_epoch_reward`: Kissat-MAB Q16 epoch reward from bumped-variable and conflict deltas.
- `vibesat_mab_ucb1_select`: general `n_arms` UCB1 arm selector (explores unpulled arms first,
  then maximizes fixed-point mean + UCB1 exploration bonus).
- `vibesat_mab_apply_arm`: applies chosen branching arm (`0 = VSIDS`, `1 = CHB`, `2 = LRB`) to
  `h->score` and rebuilds `h->heap`/`h->pos` when in stable mode.
- `vibesat_mab_switch_mode`: drop-in wrapper around `kissat_switch_search_mode` maintaining
  3-arm UCB1 bandit state in free `glue_used[8..22]` slots (never touching `glue_used[23]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Mab.Src

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! (postlude := false) mab "
#include \"kissat_internal.h\"

extern u64 f64u_add(u64 a, u64 b);
extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_from_u64(u64 x);
extern void kissat_push_heap(FullHdr *h, u32 v);
extern void kissat_switch_search_mode(FullHdr *h);

#define MAB_MAGIC       0x4D414231u
#define MAB_GU_MAGIC    8u
#define MAB_GU_ARM      9u
#define MAB_GU_TOTAL    10u
#define MAB_GU_PCONFL   11u
#define MAB_GU_PQSTAMP  12u
#define MAB_GU_PULLS    13u
#define MAB_GU_REWARDS  16u
#define MAB_ARM_VSIDS   0ULL
#define MAB_ARM_CHB     1ULL
#define MAB_ARM_LRB     2ULL
#define MAB_NUM_ARMS    3u
#define MAB_C_Q16       92682ULL

u64 vibesat_mab_ilog2(u64 x) {
  u64 r = 0ULL;
  while (x > 1ULL) {
    x = x >> 1;
    r = r + 1ULL;
  }
  return r;
}

u64 vibesat_mab_isqrt(u64 x) {
  u64 res = 0ULL;
  u64 bit = 1ULL << 62;
  while (bit > x) {
    bit = bit >> 2;
  }
  while (bit != 0ULL) {
    u64 cand = res + bit;
    if (x >= cand) {
      x = x - cand;
      res = (res >> 1) + bit;
    } else {
      res = res >> 1;
    }
    bit = bit >> 2;
  }
  return res;
}

u64 vibesat_mab_epoch_reward(u64 bumped, u64 confls) {
  if (confls == 0ULL) { return 0ULL; }
  u64 c = (confls > 0x00FFFFFFFFFFFFFFULL) ? 0x00FFFFFFFFFFFFFFULL : confls;
  u64 lg = vibesat_mab_ilog2(c + 2ULL) + 1ULL;
  u64 denom = c * lg;
  if (denom == 0ULL) { return 0ULL; }
  u64 b = (bumped > 0x0000FFFFFFFFFFFFULL) ? 0x0000FFFFFFFFFFFFULL : bumped;
  return (b << 16) / denom;
}

u64 vibesat_mab_ucb1_select(u64 *rewards, u64 *pulls, u64 n_arms,
                            u64 total, u64 c_q16) {
  if (n_arms == 0ULL) { return 0ULL; }
  u64 i = 0ULL;
  while (i < n_arms) {
    if (pulls[i] == 0ULL) { return i; }
    i = i + 1ULL;
  }
  u64 t_cap = (total > 0x00FFFFFFFFFFFFFFULL) ? 0x00FFFFFFFFFFFFFFULL : total;
  u64 log_t = vibesat_mab_ilog2(t_cap + 1ULL) + 1ULL;
  u64 best_arm = 0ULL;
  u64 best_val = 0ULL;
  i = 0ULL;
  while (i < n_arms) {
    u64 p = pulls[i];
    u64 mean = rewards[i] / p;
    u64 sq = vibesat_mab_isqrt((log_t << 20) / p);
    u64 expl = (c_q16 > 0xFFFFFFFFULL) ? 0ULL : ((c_q16 * sq) >> 10);
    u64 sc = (mean > (~0ULL) - expl) ? (~0ULL) : (mean + expl);
    if (i == 0ULL || sc > best_val) {
      best_val = sc;
      best_arm = i;
    }
    i = i + 1ULL;
  }
  return best_arm;
}

void vibesat_mab_apply_arm(FullHdr *h, u64 arm) {
  if (h->stable == 0ULL) { return; }
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars) { return; }
  u32 *fl = (u32 *)h->flags;
  u32 *qs = (u32 *)h->q_stamp;
  u64 *sc = (u64 *)h->score;
  u32 *ps = (u32 *)h->pos;
  u64 cur_st = h->q_cur_stamp;
  u64 inc = (h->scinc == 0ULL) ? 0x3FF0000000000000ULL : h->scinc;
  if (arm == MAB_ARM_CHB || arm == MAB_ARM_LRB) {
    u64 v = 0ULL;
    while (v < cv) {
      if ((fl[v] & FL_ACTIVE) != 0u) {
        u64 st = (u64)qs[v];
        u64 age = (cur_st > st) ? (cur_st - st) : 0ULL;
        if (age < 1024ULL) {
          u64 rec = 1024ULL / (age + 1ULL);
          u64 scale = (arm == MAB_ARM_CHB) ? 0x3F50000000000000ULL : 0x3F40000000000000ULL;
          u64 boost = f64u_mul(inc, f64u_mul(f64u_from_u64(rec), scale));
          u64 base_sc = (arm == MAB_ARM_LRB) ? f64u_mul(sc[v], 0x3FE8000000000000ULL) : sc[v];
          sc[v] = f64u_add(base_sc, boost);
        }
      }
      v = v + 1ULL;
    }
  }
  u64 v = 0ULL;
  while (v < cv) {
    ps[v] = 0xFFFFFFFFu;
    v = v + 1ULL;
  }
  h->heap_len = 0ULL;
  v = 0ULL;
  while (v < cv) {
    if ((fl[v] & FL_ACTIVE) != 0u) {
      kissat_push_heap(h, (u32)v);
    }
    v = v + 1ULL;
  }
}

void vibesat_mab_switch_mode(FullHdr *h) {
  kissat_switch_search_mode(h);
  u32 *gu = (u32 *)h->glue_used;
  if (gu[MAB_GU_MAGIC] != MAB_MAGIC) {
    gu[MAB_GU_MAGIC] = MAB_MAGIC;
    gu[MAB_GU_ARM] = 0u;
    gu[MAB_GU_TOTAL] = 0u;
    gu[MAB_GU_PCONFL] = (u32)h->conflicts;
    gu[MAB_GU_PQSTAMP] = (u32)h->q_cur_stamp;
    gu[MAB_GU_PULLS + 0u] = 0u;
    gu[MAB_GU_PULLS + 1u] = 0u;
    gu[MAB_GU_PULLS + 2u] = 0u;
    gu[MAB_GU_REWARDS + 0u] = 0u;
    gu[MAB_GU_REWARDS + 1u] = 0u;
    gu[MAB_GU_REWARDS + 2u] = 0u;
    return;
  }
  u32 cur_arm = gu[MAB_GU_ARM];
  if (cur_arm >= MAB_NUM_ARMS) { cur_arm = 0u; }
  u64 d_cfl = (u64)((u32)h->conflicts - gu[MAB_GU_PCONFL]);
  u64 d_st = (u64)((u32)h->q_cur_stamp - gu[MAB_GU_PQSTAMP]);
  if (d_cfl > 0ULL) {
    u64 rew = vibesat_mab_epoch_reward(d_st, d_cfl);
    u32 rew32 = (rew > 0x00FFFFFFULL) ? 0x00FFFFFFu : (u32)rew;
    u32 old_r = gu[MAB_GU_REWARDS + cur_arm];
    gu[MAB_GU_REWARDS + cur_arm] =
      (old_r > 0xFFFFFFFFu - rew32) ? 0xFFFFFFFFu : (old_r + rew32);
    if (gu[MAB_GU_PULLS + cur_arm] < 0xFFFFFFFFu) {
      gu[MAB_GU_PULLS + cur_arm] = gu[MAB_GU_PULLS + cur_arm] + 1u;
    }
    if (gu[MAB_GU_TOTAL] < 0xFFFFFFFFu) {
      gu[MAB_GU_TOTAL] = gu[MAB_GU_TOTAL] + 1u;
    }
  }
  gu[MAB_GU_PCONFL] = (u32)h->conflicts;
  gu[MAB_GU_PQSTAMP] = (u32)h->q_cur_stamp;
  if (h->stable == 0ULL) { return; }
  u32 best_arm = 0u;
  bool found_unpulled = false;
  u32 ai = 0u;
  while (ai < MAB_NUM_ARMS) {
    if (gu[MAB_GU_PULLS + ai] == 0u) {
      best_arm = ai;
      found_unpulled = true;
      break;
    }
    ai = ai + 1u;
  }
  if (!found_unpulled) {
    u64 log_t = vibesat_mab_ilog2((u64)gu[MAB_GU_TOTAL] + 1ULL) + 1ULL;
    u64 best_val = 0ULL;
    ai = 0u;
    while (ai < MAB_NUM_ARMS) {
      u64 p = (u64)gu[MAB_GU_PULLS + ai];
      u64 mean = (u64)gu[MAB_GU_REWARDS + ai] / p;
      u64 sq = vibesat_mab_isqrt((log_t << 20) / p);
      u64 expl = (MAB_C_Q16 * sq) >> 10;
      u64 sc = (mean > (~0ULL) - expl) ? (~0ULL) : (mean + expl);
      if (ai == 0u || sc > best_val) {
        best_val = sc;
        best_arm = ai;
      }
      ai = ai + 1u;
    }
  }
  gu[MAB_GU_ARM] = best_arm;
  vibesat_mab_apply_arm(h, (u64)best_arm);
}
"

end

public section

kissat_src_postlude! mab

end

end LeanQbe.T.Examples.Vibesat.Mab.Src
