/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Synchronous `ngspice-47` XSPICE `d_cosim` Bridge Header (`qz_xspice_dcosim.h`)
 *
 * Self-contained C interface matching upstream `ngspice-47` (`ngspice/cmtypes.h`
 * + `ngspice/cosim.h`) binary layout bit-for-bit, wrapping any QuartzSim model
 * (`qz_sim_abi.h`) synchronously inside SPICE's single-threaded event loop:
 *   - Zero background worker threads, zero coroutines, zero IPC pipes.
 *   - Immediate combinational (`qz_eval_comb`) and async-reset
 *     (`qz_apply_async_resets`) evaluation on analog-to-digital threshold
 *     crossings.
 *   - Coincident multi-domain NBA clock edge detection (`qz_tick_domains_mask`
 *     for both `posedge` and `negedge` domains).
 *   - Exact SPICE timestep rejection / rollback via a ring buffer of
 *     `(time_sec, qz_snapshot)` checkpoints (`qz_restore` whenever
 *     `pinfo->vtime < last_accepted_t`).
 */

#ifndef QUARTZ_XSPICE_DCOSIM_H
#define QUARTZ_XSPICE_DCOSIM_H

#include "qz_sim_abi.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================== */
/* 1. Self-Contained `ngspice-47` XSPICE `cmtypes.h` & `cosim.h` ABI Types    */
/* ========================================================================== */

#if defined(QZ_USE_SYSTEM_NGSPICE_HEADERS)
#include "ngspice/cmtypes.h"
#include "ngspice/cosim.h"
#else

#ifndef ngspice_CMTYPES_H
#define ngspice_CMTYPES_H

typedef int Boolean_t;

typedef enum {
  ZERO    = 0,
  ONE     = 1,
  UNKNOWN = 2
} Digital_State_t;

typedef enum {
  STRONG       = 0,
  RESISTIVE    = 1,
  HI_IMPEDANCE = 2,
  UNDETERMINED = 3
} Digital_Strength_t;

typedef struct {
  Digital_State_t    state;
  Digital_Strength_t strength;
} Digital_t;

#endif /* ngspice_CMTYPES_H */

#ifndef QZ_NGSPICE_COSIM_STRUCT_DEFINED
#define QZ_NGSPICE_COSIM_STRUCT_DEFINED

typedef enum {
  Normal      = 0,
  After_input = 1,
  Both        = 2
} Cosim_method;

struct co_info {
  unsigned int   in_count;
  unsigned int   out_count;
  unsigned int   inout_count;
  void         (*cleanup)(struct co_info* pinfo);
  void         (*step)(struct co_info* pinfo);
  void         (*in_fn)(struct co_info* pinfo, unsigned int bit_idx, Digital_t* val);
  void         (*out_fn)(struct co_info* pinfo, unsigned int bit_idx, Digital_t* val);
  void*          handle;
  volatile double vtime;
  Cosim_method   method;
  unsigned int   lib_argc;
  unsigned int   sim_argc;
  const char* const* lib_argv;
  const char* const* sim_argv;
  void*        (*dlopen_fn)(const char* fn);
};

/* Entrypoints looked up by ngspice-47 `d_cosim` code model */
void Cosim_setup(struct co_info* pinfo);
void Cosim_step(struct co_info* pinfo);

#endif /* QZ_NGSPICE_COSIM_STRUCT_DEFINED */
#endif /* QZ_USE_SYSTEM_NGSPICE_HEADERS */

/* ========================================================================== */
/* 2. Direct C Control & Telemetry API (For Harnesses & Diagnostics)          */
/* ========================================================================== */

#define QZ_DCOSIM_DEFAULT_RING_CAP 256U

typedef struct qz_dcosim_ctx_t qz_dcosim_ctx_t;

/* Explicit initialization with a specified `lib<top>.so` path and checkpoint
 * ring buffer capacity (returns 0 on success, < 0 on error). */
int qz_dcosim_init_with_so(
    struct co_info* pinfo,
    const char*     model_so_path,
    uint32_t        ring_capacity,
    int             lsb_first);

/* Retrieve opaque bridge context from `pinfo->handle`. */
qz_dcosim_ctx_t* qz_dcosim_get_ctx(const struct co_info* pinfo);

/* Retrieve underlying QuartzSim `qz_create()` model context pointer. */
void* qz_dcosim_model_ctx(const qz_dcosim_ctx_t* dc);

/* Telemetry counters for rollback & checkpoint verification. */
uint64_t qz_dcosim_rollback_count(const qz_dcosim_ctx_t* dc);
uint32_t qz_dcosim_checkpoint_count(const qz_dcosim_ctx_t* dc);
double   qz_dcosim_last_accepted_time(const qz_dcosim_ctx_t* dc);

/* Copy current model `qz_snapshot` bytes into `dst` (returns `qz_state_bytes`). */
size_t qz_dcosim_snapshot_current(
    const qz_dcosim_ctx_t* dc, void* dst, size_t max_bytes);

#ifdef __cplusplus
}
#endif

#endif /* QUARTZ_XSPICE_DCOSIM_H */
