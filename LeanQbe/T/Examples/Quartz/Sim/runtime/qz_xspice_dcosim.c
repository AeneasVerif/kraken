/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Synchronous `ngspice-47` XSPICE `d_cosim` Shared-Library Bridge
 * (`qz_xspice_dcosim.c`)
 *
 * Wraps `qz_sim_abi.h` via `dlopen` (or static link with `-DQZ_DCOSIM_STATIC_ABI`)
 * with zero worker threads and exact SPICE timestep rejection / rollback via a
 * ring buffer of `(time_sec, qz_snapshot, port_states)` checkpoints.
 */

#include "qz_xspice_dcosim.h"

#include <dlfcn.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ========================================================================== */
/* 1. Dynamically Loaded `qz_sim_abi.h` Function Table                        */
/* ========================================================================== */

typedef struct qz_abi_vtable_t {
  void*                   (*create)(void);
  void                    (*destroy)(void*);
  void                    (*reset_state)(void*);
  size_t                  (*state_bytes)(const void*);
  void                    (*snapshot)(const void*, void*);
  void                    (*restore)(void*, const void*);
  void                    (*eval_comb)(void*);
  void                    (*apply_async_resets)(void*);
  void                    (*tick_domains_mask)(void*, uint64_t);
  uint32_t                (*num_domains)(const void*);
  const qz_domain_desc_t* (*domain_info)(const void*, uint32_t);
  uint32_t                (*num_signals)(const void*);
  const qz_signal_desc_t* (*signal_info)(const void*, uint32_t);
  void                    (*get_bits)(const void*, uint32_t, uint64_t*);
  void                    (*set_bits)(void*, uint32_t, const uint64_t*);
  int                     (*is_4state)(const void*);
  void                    (*get_xmask)(const void*, uint32_t, uint64_t*);
  void                    (*set_xmask)(void*, uint32_t, const uint64_t*);
  void                    (*set_time_fs)(void*, uint64_t);
} qz_abi_vtable_t;

/* ========================================================================== */
/* 2. Port Bit Mapping & Checkpoint Ring Buffer Structures                    */
/* ========================================================================== */

typedef struct qz_port_sig_t {
  uint32_t sig_id;
  uint32_t width;
  uint32_t n_limbs;
  uint32_t limb_offset;
  uint64_t pos_dom_mask; /* domains fired on 0 -> 1 transition of 1b clock */
  uint64_t neg_dom_mask; /* domains fired on 1 -> 0 transition of 1b clock */
} qz_port_sig_t;

typedef struct qz_bit_ref_t {
  uint32_t port_idx;   /* index into `in_ports` or `out_ports` */
  uint32_t bit_offset; /* 0 = LSB .. width - 1 = MSB */
} qz_bit_ref_t;

typedef struct qz_checkpoint_t {
  double         time_sec;
  uint8_t*       snap_buf;         /* `state_bytes` POD snapshot */
  uint64_t*      in_v_limbs;       /* `total_in_limbs` committed input bits */
  uint64_t*      in_x_limbs;       /* `total_in_limbs` committed input xmask */
  uint8_t*       out_states;       /* `out_bit_count` Digital_State_t values */
} qz_checkpoint_t;

struct qz_dcosim_ctx_t {
  void*            dl_handle;
  int              owns_dl_handle;
  qz_abi_vtable_t  vt;
  void*            model_ctx;
  size_t           state_bytes;
  int              is_4state;

  /* Flattened input signals & bit map */
  uint32_t         n_in_sigs;
  qz_port_sig_t*   in_sigs;
  uint32_t         total_in_limbs;
  uint64_t*        cur_in_v;        /* staged input value limbs */
  uint64_t*        cur_in_x;        /* staged input xmask limbs */
  uint64_t*        prev_clk_in_v;   /* last committed input value limbs */
  uint8_t*         in_sig_dirty;    /* per-input-signal dirty flag */
  int              any_in_dirty;
  uint32_t         in_bit_count;
  qz_bit_ref_t*    in_bit_map;

  /* Flattened output signals & bit map */
  uint32_t         n_out_sigs;
  qz_port_sig_t*   out_sigs;
  uint32_t         max_out_limbs;
  uint64_t*        scratch_v;
  uint64_t*        scratch_x;
  uint32_t         out_bit_count;
  qz_bit_ref_t*    out_bit_map;
  uint8_t*         prev_out_states; /* Digital_State_t per output bit */
  int              first_step_done;
  int              pending_rollback_resync;

  /* SPICE Timestep Acceptance & Rollback Ring Buffer */
  double           last_accepted_t;
  uint32_t         ring_cap;
  uint32_t         ring_head;       /* index of oldest valid checkpoint */
  uint32_t         ring_count;      /* number of valid checkpoints in ring */
  qz_checkpoint_t* ring;
  uint64_t         rollback_count;
};

static const double kTimeEpsSec = 1.0e-18;

/* ========================================================================== */
/* 3. Dynamic Symbol Loader                                                   */
/* ========================================================================== */

#if !defined(QZ_DCOSIM_STATIC_ABI)
static int load_sym(void* h, const char* name, void* dst_fn_ptr) {
  void* sym = dlsym(h, name);
  if (!sym) {
    fprintf(stderr, "[qz_xspice_dcosim] missing symbol '%s': %s\n",
            name, dlerror());
    return -1;
  }
  memcpy(dst_fn_ptr, &sym, sizeof(void*));
  return 0;
}
#endif

static int bind_vtable(qz_dcosim_ctx_t* dc, struct co_info* pinfo,
                       const char* so_path) {
#if defined(QZ_DCOSIM_STATIC_ABI)
  (void)pinfo;
  (void)so_path;
  dc->dl_handle = NULL;
  dc->owns_dl_handle = 0;
  dc->vt.create             = qz_create;
  dc->vt.destroy            = qz_destroy;
  dc->vt.reset_state        = qz_reset_state;
  dc->vt.state_bytes        = qz_state_bytes;
  dc->vt.snapshot           = qz_snapshot;
  dc->vt.restore            = qz_restore;
  dc->vt.eval_comb          = qz_eval_comb;
  dc->vt.apply_async_resets = qz_apply_async_resets;
  dc->vt.tick_domains_mask  = qz_tick_domains_mask;
  dc->vt.num_domains        = qz_num_domains;
  dc->vt.domain_info        = qz_domain_info;
  dc->vt.num_signals        = qz_num_signals;
  dc->vt.signal_info        = qz_signal_info;
  dc->vt.get_bits           = qz_get_bits;
  dc->vt.set_bits           = qz_set_bits;
  dc->vt.is_4state          = qz_is_4state;
  dc->vt.get_xmask          = qz_get_xmask;
  dc->vt.set_xmask          = qz_set_xmask;
  dc->vt.set_time_fs        = qz_set_time_fs;
  return 0;
#else
  if (!so_path || !so_path[0]) {
    fprintf(stderr, "[qz_xspice_dcosim] no QuartzSim model .so path provided\n");
    return -1;
  }
  if (pinfo && pinfo->dlopen_fn) {
    dc->dl_handle = pinfo->dlopen_fn(so_path);
    dc->owns_dl_handle = 0;
  } else {
    dc->dl_handle = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    dc->owns_dl_handle = 1;
  }
  if (!dc->dl_handle) {
    fprintf(stderr, "[qz_xspice_dcosim] dlopen('%s') failed: %s\n",
            so_path, dlerror());
    return -1;
  }
  void* h = dc->dl_handle;
  if (load_sym(h, "qz_create",             &dc->vt.create)             != 0 ||
      load_sym(h, "qz_destroy",            &dc->vt.destroy)            != 0 ||
      load_sym(h, "qz_reset_state",        &dc->vt.reset_state)        != 0 ||
      load_sym(h, "qz_state_bytes",        &dc->vt.state_bytes)        != 0 ||
      load_sym(h, "qz_snapshot",           &dc->vt.snapshot)           != 0 ||
      load_sym(h, "qz_restore",            &dc->vt.restore)            != 0 ||
      load_sym(h, "qz_eval_comb",          &dc->vt.eval_comb)          != 0 ||
      load_sym(h, "qz_apply_async_resets", &dc->vt.apply_async_resets) != 0 ||
      load_sym(h, "qz_tick_domains_mask",  &dc->vt.tick_domains_mask)  != 0 ||
      load_sym(h, "qz_num_domains",        &dc->vt.num_domains)        != 0 ||
      load_sym(h, "qz_domain_info",        &dc->vt.domain_info)        != 0 ||
      load_sym(h, "qz_num_signals",        &dc->vt.num_signals)        != 0 ||
      load_sym(h, "qz_signal_info",        &dc->vt.signal_info)        != 0 ||
      load_sym(h, "qz_get_bits",           &dc->vt.get_bits)           != 0 ||
      load_sym(h, "qz_set_bits",           &dc->vt.set_bits)           != 0 ||
      load_sym(h, "qz_is_4state",          &dc->vt.is_4state)          != 0 ||
      load_sym(h, "qz_get_xmask",          &dc->vt.get_xmask)          != 0 ||
      load_sym(h, "qz_set_xmask",          &dc->vt.set_xmask)          != 0 ||
      load_sym(h, "qz_set_time_fs",        &dc->vt.set_time_fs)        != 0) {
    return -1;
  }
  return 0;
#endif
}

/* ========================================================================== */
/* 4. Checkpoint Ring Buffer Save & Rollback                                  */
/* ========================================================================== */

static uint64_t sec_to_fs(double t_sec) {
  if (t_sec <= 0.0) return 0U;
  double fs = floor(t_sec * 1.0e15 + 0.5);
  if (fs >= (double)UINT64_MAX) return UINT64_MAX;
  return (uint64_t)fs;
}

static void capture_output_states(qz_dcosim_ctx_t* dc, uint8_t* dst_states) {
  for (uint32_t p = 0; p < dc->n_out_sigs; ++p) {
    const qz_port_sig_t* ps = &dc->out_sigs[p];
    memset(dc->scratch_v, 0, (size_t)ps->n_limbs * sizeof(uint64_t));
    memset(dc->scratch_x, 0, (size_t)ps->n_limbs * sizeof(uint64_t));
    dc->vt.get_bits(dc->model_ctx, ps->sig_id, dc->scratch_v);
    if (dc->is_4state) {
      dc->vt.get_xmask(dc->model_ctx, ps->sig_id, dc->scratch_x);
    }
  }
  /* Walk bit map in order so each bit gets its exact Digital_State_t */
  uint32_t cached_port = UINT32_MAX;
  for (uint32_t b = 0; b < dc->out_bit_count; ++b) {
    uint32_t p = dc->out_bit_map[b].port_idx;
    uint32_t off = dc->out_bit_map[b].bit_offset;
    if (p != cached_port) {
      const qz_port_sig_t* ps = &dc->out_sigs[p];
      memset(dc->scratch_v, 0, (size_t)ps->n_limbs * sizeof(uint64_t));
      memset(dc->scratch_x, 0, (size_t)ps->n_limbs * sizeof(uint64_t));
      dc->vt.get_bits(dc->model_ctx, ps->sig_id, dc->scratch_v);
      if (dc->is_4state) {
        dc->vt.get_xmask(dc->model_ctx, ps->sig_id, dc->scratch_x);
      }
      cached_port = p;
    }
    uint32_t w_idx = off / 64U;
    uint32_t b_idx = off % 64U;
    int xb = (int)((dc->scratch_x[w_idx] >> b_idx) & UINT64_C(1));
    int vb = (int)((dc->scratch_v[w_idx] >> b_idx) & UINT64_C(1));
    dst_states[b] = xb ? (uint8_t)UNKNOWN : (vb ? (uint8_t)ONE : (uint8_t)ZERO);
  }
}

static void record_checkpoint(qz_dcosim_ctx_t* dc, double t_sec) {
  if (dc->ring_cap == 0U) return;

  /* If top of ring is at the exact same timestamp, overwrite it in-place
   * (e.g. multiple delta / method=Both calls at the same SPICE timepoint). */
  uint32_t slot = 0U;
  if (dc->ring_count > 0U) {
    uint32_t newest = (dc->ring_head + dc->ring_count - 1U) % dc->ring_cap;
    if (fabs(dc->ring[newest].time_sec - t_sec) <= kTimeEpsSec) {
      slot = newest;
    } else if (dc->ring_count < dc->ring_cap) {
      slot = (dc->ring_head + dc->ring_count) % dc->ring_cap;
      dc->ring_count++;
    } else {
      slot = dc->ring_head;
      dc->ring_head = (dc->ring_head + 1U) % dc->ring_cap;
    }
  } else {
    slot = 0U;
    dc->ring_head = 0U;
    dc->ring_count = 1U;
  }

  qz_checkpoint_t* cp = &dc->ring[slot];
  cp->time_sec = t_sec;
  dc->vt.snapshot(dc->model_ctx, cp->snap_buf);
  if (dc->total_in_limbs > 0U) {
    memcpy(cp->in_v_limbs, dc->prev_clk_in_v,
           (size_t)dc->total_in_limbs * sizeof(uint64_t));
    memcpy(cp->in_x_limbs, dc->cur_in_x,
           (size_t)dc->total_in_limbs * sizeof(uint64_t));
  }
  if (dc->out_bit_count > 0U) {
    memcpy(cp->out_states, dc->prev_out_states, (size_t)dc->out_bit_count);
  }
}

static void rollback_to_time(qz_dcosim_ctx_t* dc, double target_t_sec) {
  if (dc->ring_count == 0U) return;

  /* Pop all speculative checkpoints strictly newer than `target_t_sec`. */
  while (dc->ring_count > 1U) {
    uint32_t newest = (dc->ring_head + dc->ring_count - 1U) % dc->ring_cap;
    if (dc->ring[newest].time_sec > target_t_sec + kTimeEpsSec) {
      dc->ring_count--;
    } else {
      break;
    }
  }

  uint32_t best = (dc->ring_head + dc->ring_count - 1U) % dc->ring_cap;
  const qz_checkpoint_t* cp = &dc->ring[best];

  dc->vt.restore(dc->model_ctx, cp->snap_buf);
  if (dc->total_in_limbs > 0U) {
    memcpy(dc->cur_in_v, cp->in_v_limbs,
           (size_t)dc->total_in_limbs * sizeof(uint64_t));
    memcpy(dc->prev_clk_in_v, cp->in_v_limbs,
           (size_t)dc->total_in_limbs * sizeof(uint64_t));
    memcpy(dc->cur_in_x, cp->in_x_limbs,
           (size_t)dc->total_in_limbs * sizeof(uint64_t));
  }
  if (dc->n_in_sigs > 0U) {
    memset(dc->in_sig_dirty, 0, (size_t)dc->n_in_sigs);
  }
  dc->any_in_dirty = 0;
  if (dc->out_bit_count > 0U) {
    memcpy(dc->prev_out_states, cp->out_states, (size_t)dc->out_bit_count);
  }
  dc->last_accepted_t = cp->time_sec;
  dc->pending_rollback_resync = 1;
  dc->rollback_count++;
}

/* ========================================================================== */
/* 5. Synchronous XSPICE `d_cosim` Callbacks (`in_fn`, `step`, `cleanup`)     */
/* ========================================================================== */

static void qz_dcosim_in_fn(struct co_info* pinfo, unsigned int bit_idx,
                            Digital_t* val) {
  if (!pinfo || !pinfo->handle || !val) return;
  qz_dcosim_ctx_t* dc = (qz_dcosim_ctx_t*)pinfo->handle;

  double t_now = pinfo->vtime;
  if (t_now + kTimeEpsSec < dc->last_accepted_t) {
    rollback_to_time(dc, t_now);
  }

  if (bit_idx >= dc->in_bit_count) return;
  uint32_t p_idx = dc->in_bit_map[bit_idx].port_idx;
  uint32_t b_off = dc->in_bit_map[bit_idx].bit_offset;
  const qz_port_sig_t* ps = &dc->in_sigs[p_idx];

  uint32_t limb_idx = ps->limb_offset + (b_off / 64U);
  uint64_t bit_mask = UINT64_C(1) << (b_off % 64U);

  int is_unk = (val->state == UNKNOWN) || (val->strength == HI_IMPEDANCE) ||
               (val->strength == UNDETERMINED);
  if (is_unk) {
    if (!dc->is_4state) return; /* Ignore X in 2-state builds (matches Verilator shim) */
    dc->cur_in_v[limb_idx] &= ~bit_mask;
    dc->cur_in_x[limb_idx] |= bit_mask;
  } else {
    if (val->state == ONE) {
      dc->cur_in_v[limb_idx] |= bit_mask;
    } else {
      dc->cur_in_v[limb_idx] &= ~bit_mask;
    }
    dc->cur_in_x[limb_idx] &= ~bit_mask;
  }

  dc->in_sig_dirty[p_idx] = 1U;
  dc->any_in_dirty = 1;
}

static void qz_dcosim_step(struct co_info* pinfo) {
  if (!pinfo || !pinfo->handle) return;
  qz_dcosim_ctx_t* dc = (qz_dcosim_ctx_t*)pinfo->handle;

  double t_now = pinfo->vtime;
  if (t_now + kTimeEpsSec < dc->last_accepted_t) {
    rollback_to_time(dc, t_now);
  }
  int force_out_resync = (!dc->first_step_done) || dc->pending_rollback_resync;

  dc->vt.set_time_fs(dc->model_ctx, sec_to_fs(t_now));

  /* Apply staged input bit changes and detect active clock edges! */
  uint64_t dom_mask = 0U;
  if (dc->any_in_dirty) {
    for (uint32_t p = 0; p < dc->n_in_sigs; ++p) {
      if (!dc->in_sig_dirty[p]) continue;
      dc->in_sig_dirty[p] = 0U;
      const qz_port_sig_t* ps = &dc->in_sigs[p];
      uint32_t loff = ps->limb_offset;

      if (ps->width == 1U && (ps->pos_dom_mask | ps->neg_dom_mask) != 0U) {
        uint64_t prev_b = dc->prev_clk_in_v[loff] & UINT64_C(1);
        uint64_t curr_b = dc->cur_in_v[loff] & UINT64_C(1);
        uint64_t curr_x = dc->cur_in_x[loff] & UINT64_C(1);
        if (curr_x == 0U) {
          if (prev_b == 0U && curr_b == 1U) dom_mask |= ps->pos_dom_mask;
          if (prev_b == 1U && curr_b == 0U) dom_mask |= ps->neg_dom_mask;
        }
      }

      dc->vt.set_bits(dc->model_ctx, ps->sig_id, &dc->cur_in_v[loff]);
      if (dc->is_4state) {
        dc->vt.set_xmask(dc->model_ctx, ps->sig_id, &dc->cur_in_x[loff]);
      }
      memcpy(&dc->prev_clk_in_v[loff], &dc->cur_in_v[loff],
             (size_t)ps->n_limbs * sizeof(uint64_t));
    }
    dc->any_in_dirty = 0;
  }

  /* Evaluate combinational cones & async resets before and after domain ticks */
  dc->vt.eval_comb(dc->model_ctx);
  dc->vt.apply_async_resets(dc->model_ctx);
  if (dom_mask != 0U) {
    dc->vt.tick_domains_mask(dc->model_ctx, dom_mask);
    dc->vt.apply_async_resets(dc->model_ctx);
  }
  dc->vt.eval_comb(dc->model_ctx);

  /* Scan outputs and emit XSPICE events via `pinfo->out_fn` */
  if (dc->out_bit_count > 0U) {
    uint8_t* new_out = (uint8_t*)malloc((size_t)dc->out_bit_count);
    if (new_out) {
      capture_output_states(dc, new_out);
      for (uint32_t b = 0; b < dc->out_bit_count; ++b) {
        if (force_out_resync || new_out[b] != dc->prev_out_states[b]) {
          dc->prev_out_states[b] = new_out[b];
          if (pinfo->out_fn) {
            Digital_t oval;
            oval.state = (Digital_State_t)new_out[b];
            oval.strength = STRONG;
            pinfo->out_fn(pinfo, b, &oval);
          }
        }
      }
      free(new_out);
    }
  }
  dc->first_step_done = 1;
  dc->pending_rollback_resync = 0;

  dc->last_accepted_t = t_now;
  record_checkpoint(dc, t_now);
}

static void qz_dcosim_cleanup(struct co_info* pinfo) {
  if (!pinfo || !pinfo->handle) return;
  qz_dcosim_ctx_t* dc = (qz_dcosim_ctx_t*)pinfo->handle;

  if (dc->ring) {
    for (uint32_t i = 0; i < dc->ring_cap; ++i) {
      free(dc->ring[i].snap_buf);
      free(dc->ring[i].in_v_limbs);
      free(dc->ring[i].in_x_limbs);
      free(dc->ring[i].out_states);
    }
    free(dc->ring);
  }

  if (dc->model_ctx && dc->vt.destroy) {
    dc->vt.destroy(dc->model_ctx);
  }
  if (dc->dl_handle && dc->owns_dl_handle) {
    dlclose(dc->dl_handle);
  }

  free(dc->in_sigs);
  free(dc->cur_in_v);
  free(dc->cur_in_x);
  free(dc->prev_clk_in_v);
  free(dc->in_sig_dirty);
  free(dc->in_bit_map);
  free(dc->out_sigs);
  free(dc->scratch_v);
  free(dc->scratch_x);
  free(dc->out_bit_map);
  free(dc->prev_out_states);
  free(dc);
  pinfo->handle = NULL;
}

/* ========================================================================== */
/* 6. Initialization & XSPICE `Cosim_setup` / `Cosim_step` Entrypoints        */
/* ========================================================================== */

int qz_dcosim_init_with_so(struct co_info* pinfo, const char* model_so_path,
                           uint32_t ring_capacity, int lsb_first) {
  if (!pinfo) return -1;
  qz_dcosim_ctx_t* dc = (qz_dcosim_ctx_t*)calloc(1, sizeof(qz_dcosim_ctx_t));
  if (!dc) return -1;

  if (bind_vtable(dc, pinfo, model_so_path) != 0) {
    free(dc);
    return -1;
  }

  dc->model_ctx = dc->vt.create();
  if (!dc->model_ctx) {
    if (dc->dl_handle && dc->owns_dl_handle) dlclose(dc->dl_handle);
    free(dc);
    return -1;
  }

  dc->state_bytes = dc->vt.state_bytes(dc->model_ctx);
  dc->is_4state = dc->vt.is_4state(dc->model_ctx);

  /* Discover all inputs, outputs, and clock domains via `qz_sim_abi.h` */
  uint32_t n_sigs = dc->vt.num_signals(dc->model_ctx);
  uint32_t n_doms = dc->vt.num_domains(dc->model_ctx);

  uint32_t n_in = 0U, n_out = 0U;
  uint32_t in_bits = 0U, out_bits = 0U;
  uint32_t in_limbs = 0U, max_out_l = 1U;

  for (uint32_t i = 0; i < n_sigs; ++i) {
    const qz_signal_desc_t* sd = dc->vt.signal_info(dc->model_ctx, i);
    if (!sd || sd->width == 0U) continue;
    uint32_t nl = (sd->width + 63U) / 64U;
    if (sd->kind == QZ_SIG_INPUT) {
      n_in++;
      in_bits += sd->width;
      in_limbs += nl;
    } else if (sd->kind == QZ_SIG_OUTPUT) {
      n_out++;
      out_bits += sd->width;
      if (nl > max_out_l) max_out_l = nl;
    }
  }

  dc->n_in_sigs = n_in;
  dc->total_in_limbs = in_limbs;
  dc->in_bit_count = in_bits;
  dc->n_out_sigs = n_out;
  dc->max_out_limbs = max_out_l;
  dc->out_bit_count = out_bits;

  if (n_in > 0U) {
    dc->in_sigs = (qz_port_sig_t*)calloc(n_in, sizeof(qz_port_sig_t));
    dc->cur_in_v = (uint64_t*)calloc(in_limbs, sizeof(uint64_t));
    dc->cur_in_x = (uint64_t*)calloc(in_limbs, sizeof(uint64_t));
    dc->prev_clk_in_v = (uint64_t*)calloc(in_limbs, sizeof(uint64_t));
    dc->in_sig_dirty = (uint8_t*)calloc(n_in, sizeof(uint8_t));
    dc->in_bit_map = (qz_bit_ref_t*)calloc(in_bits, sizeof(qz_bit_ref_t));
  }
  if (n_out > 0U) {
    dc->out_sigs = (qz_port_sig_t*)calloc(n_out, sizeof(qz_port_sig_t));
    dc->out_bit_map = (qz_bit_ref_t*)calloc(out_bits, sizeof(qz_bit_ref_t));
    dc->prev_out_states = (uint8_t*)calloc(out_bits, sizeof(uint8_t));
  }
  dc->scratch_v = (uint64_t*)calloc(max_out_l, sizeof(uint64_t));
  dc->scratch_x = (uint64_t*)calloc(max_out_l, sizeof(uint64_t));

  uint32_t in_p = 0U, out_p = 0U;
  uint32_t in_b_cursor = 0U, out_b_cursor = 0U;
  uint32_t cur_loff = 0U;

  for (uint32_t i = 0; i < n_sigs; ++i) {
    const qz_signal_desc_t* sd = dc->vt.signal_info(dc->model_ctx, i);
    if (!sd || sd->width == 0U) continue;
    uint32_t nl = (sd->width + 63U) / 64U;

    if (sd->kind == QZ_SIG_INPUT) {
      qz_port_sig_t* ps = &dc->in_sigs[in_p];
      ps->sig_id = sd->id;
      ps->width = sd->width;
      ps->n_limbs = nl;
      ps->limb_offset = cur_loff;
      ps->pos_dom_mask = 0U;
      ps->neg_dom_mask = 0U;

      /* Match 1-bit clock inputs against `qz_domain_info` by exact name */
      if (sd->width == 1U && sd->name) {
        for (uint32_t d = 0; d < n_doms && d < 64U; ++d) {
          const qz_domain_desc_t* dd = dc->vt.domain_info(dc->model_ctx, d);
          if (dd && dd->name && strcmp(dd->name, sd->name) == 0) {
            if (dd->edge == 0U) ps->pos_dom_mask |= (UINT64_C(1) << d);
            else                ps->neg_dom_mask |= (UINT64_C(1) << d);
          }
        }
      }

      /* Read initial input bits */
      dc->vt.get_bits(dc->model_ctx, sd->id, &dc->cur_in_v[cur_loff]);
      memcpy(&dc->prev_clk_in_v[cur_loff], &dc->cur_in_v[cur_loff],
             (size_t)nl * sizeof(uint64_t));

      for (uint32_t k = 0; k < sd->width; ++k) {
        uint32_t boff = lsb_first ? k : (sd->width - 1U - k);
        dc->in_bit_map[in_b_cursor].port_idx = in_p;
        dc->in_bit_map[in_b_cursor].bit_offset = boff;
        in_b_cursor++;
      }
      cur_loff += nl;
      in_p++;
    } else if (sd->kind == QZ_SIG_OUTPUT) {
      qz_port_sig_t* ps = &dc->out_sigs[out_p];
      ps->sig_id = sd->id;
      ps->width = sd->width;
      ps->n_limbs = nl;
      ps->limb_offset = 0U;

      for (uint32_t k = 0; k < sd->width; ++k) {
        uint32_t boff = lsb_first ? k : (sd->width - 1U - k);
        dc->out_bit_map[out_b_cursor].port_idx = out_p;
        dc->out_bit_map[out_b_cursor].bit_offset = boff;
        out_b_cursor++;
      }
      out_p++;
    }
  }

  /* Allocate checkpoint ring buffer */
  dc->ring_cap = (ring_capacity == 0U) ? QZ_DCOSIM_DEFAULT_RING_CAP : ring_capacity;
  dc->ring = (qz_checkpoint_t*)calloc(dc->ring_cap, sizeof(qz_checkpoint_t));
  for (uint32_t i = 0; i < dc->ring_cap; ++i) {
    dc->ring[i].snap_buf = (uint8_t*)calloc(1, dc->state_bytes ? dc->state_bytes : 1U);
    if (in_limbs > 0U) {
      dc->ring[i].in_v_limbs = (uint64_t*)calloc(in_limbs, sizeof(uint64_t));
      dc->ring[i].in_x_limbs = (uint64_t*)calloc(in_limbs, sizeof(uint64_t));
    }
    if (out_bits > 0U) {
      dc->ring[i].out_states = (uint8_t*)calloc(out_bits, sizeof(uint8_t));
    }
  }

  /* Establish t = 0 baseline checkpoint */
  dc->vt.eval_comb(dc->model_ctx);
  if (out_bits > 0U) {
    capture_output_states(dc, dc->prev_out_states);
  }
  dc->last_accepted_t = 0.0;
  record_checkpoint(dc, 0.0);

  /* Populate XSPICE `co_info` structure */
  pinfo->in_count = in_bits;
  pinfo->out_count = out_bits;
  pinfo->inout_count = 0U;
  pinfo->cleanup = qz_dcosim_cleanup;
  pinfo->step = qz_dcosim_step;
  pinfo->in_fn = qz_dcosim_in_fn;
  pinfo->handle = dc;
  pinfo->method = Both;
  return 0;
}

void Cosim_setup(struct co_info* pinfo) {
  if (!pinfo) return;

  const char* so_path = NULL;
  uint32_t ring_cap = QZ_DCOSIM_DEFAULT_RING_CAP;
  int lsb_first = 0;

  if (pinfo->lib_argc >= 1U && pinfo->lib_argv && pinfo->lib_argv[0] &&
      pinfo->lib_argv[0][0]) {
    so_path = pinfo->lib_argv[0];
  }
  for (unsigned int i = 0; i < pinfo->sim_argc && pinfo->sim_argv; ++i) {
    const char* arg = pinfo->sim_argv[i];
    if (!arg || !arg[0]) continue;
    if (strncmp(arg, "model=", 6) == 0) {
      so_path = arg + 6;
    } else if (strncmp(arg, "ring_cap=", 9) == 0) {
      long v = strtol(arg + 9, NULL, 10);
      if (v > 0) ring_cap = (uint32_t)v;
    } else if (strcmp(arg, "bit_order=lsb") == 0) {
      lsb_first = 1;
    } else if (strcmp(arg, "bit_order=msb") == 0) {
      lsb_first = 0;
    } else if (!so_path) {
      so_path = arg;
    }
  }
  if (!so_path) {
    so_path = getenv("QZ_DCOSIM_MODEL");
  }
  const char* env_cap = getenv("QZ_DCOSIM_RING_CAP");
  if (env_cap && env_cap[0]) {
    long v = strtol(env_cap, NULL, 10);
    if (v > 0) ring_cap = (uint32_t)v;
  }

  if (qz_dcosim_init_with_so(pinfo, so_path, ring_cap, lsb_first) != 0) {
    fprintf(stderr, "[qz_xspice_dcosim] Cosim_setup failed\n");
    pinfo->handle = NULL;
  }
}

void Cosim_step(struct co_info* pinfo) {
  qz_dcosim_step(pinfo);
}

/* ========================================================================== */
/* 7. Telemetry & Inspection Accessors                                        */
/* ========================================================================== */

qz_dcosim_ctx_t* qz_dcosim_get_ctx(const struct co_info* pinfo) {
  return pinfo ? (qz_dcosim_ctx_t*)pinfo->handle : NULL;
}

void* qz_dcosim_model_ctx(const qz_dcosim_ctx_t* dc) {
  return dc ? dc->model_ctx : NULL;
}

uint64_t qz_dcosim_rollback_count(const qz_dcosim_ctx_t* dc) {
  return dc ? dc->rollback_count : 0U;
}

uint32_t qz_dcosim_checkpoint_count(const qz_dcosim_ctx_t* dc) {
  return dc ? dc->ring_count : 0U;
}

double qz_dcosim_last_accepted_time(const qz_dcosim_ctx_t* dc) {
  return dc ? dc->last_accepted_t : 0.0;
}

size_t qz_dcosim_snapshot_current(const qz_dcosim_ctx_t* dc, void* dst,
                                  size_t max_bytes) {
  if (!dc || !dc->model_ctx) return 0U;
  if (dst && max_bytes >= dc->state_bytes) {
    dc->vt.snapshot(dc->model_ctx, dst);
  }
  return dc->state_bytes;
}
