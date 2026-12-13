/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Synchronous XSPICE `d_cosim` Timestep Rejection & Rollback Test Harness
 * (`test_xspice_rollback.c`)
 *
 * Drives `qz_xspice_dcosim.c` through analog-to-digital threshold crossings,
 * posedge/negedge clock transitions, and a rejected SPICE timestep rollback
 * (`t = 0ns -> 5ns -> 10ns -> [15ns REJECTED] -> rollback to 12ns -> 15ns`)
 * and proves 100% bit-exact POD snapshot + output-pin parity against a clean
 * monotonic reference simulation (`0ns -> 5ns -> 10ns -> 12ns -> 15ns`)!
 */

#include "qz_xspice_dcosim.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_OUT_BITS 64U

typedef struct harness_out_capture_t {
  Digital_State_t states[MAX_OUT_BITS];
  uint64_t        events;
} harness_out_capture_t;

static harness_out_capture_t* g_active_cap = NULL;

static void harness_out_fn(struct co_info* pinfo, unsigned int bit_idx,
                           Digital_t* val) {
  (void)pinfo;
  if (g_active_cap && bit_idx < MAX_OUT_BITS && val) {
    g_active_cap->states[bit_idx] = val->state;
    g_active_cap->events++;
  }
}

static void drive_bit(struct co_info* info, unsigned int bit_idx, int val) {
  Digital_t dv;
  dv.state = val ? ONE : ZERO;
  dv.strength = STRONG;
  info->in_fn(info, bit_idx, &dv);
}

/*
 * Target mixed-signal DUT (`xspice_mixed_dut.v`) input pin bit map (MSB-first):
 *   bit 0: clk          (1b, posedge domain)
 *   bit 1: samp_clk_n   (1b, negedge domain)
 *   bit 2: rst_n        (1b, active-low async reset)
 *   bit 3: comp_thresh  (1b, analog comparator threshold crossing)
 *   bits 4..7: trim[3:0] (4b, MSB=bit 4 .. LSB=bit 7)
 */
static void step_at(struct co_info* info, double t_ns,
                    int clk, int samp_clk_n, int rst_n, int comp, int trim4) {
  info->vtime = t_ns * 1.0e-9;
  drive_bit(info, 0U, clk);
  drive_bit(info, 1U, samp_clk_n);
  drive_bit(info, 2U, rst_n);
  drive_bit(info, 3U, comp);
  drive_bit(info, 4U, (trim4 >> 3) & 1);
  drive_bit(info, 5U, (trim4 >> 2) & 1);
  drive_bit(info, 6U, (trim4 >> 1) & 1);
  drive_bit(info, 7U, trim4 & 1);
  info->step(info);
}

int main(int argc, char** argv) {
  if (argc < 2) {
    fprintf(stderr, "Usage: %s <path/to/libxspice_mixed_dut.so>\n", argv[0]);
    return 2;
  }
  const char* dut_so = argv[1];
  const char* lib_args[1] = {dut_so};

  /* ------------------------------------------------------------------------ */
  /* Run A: Trajectory WITH SPICE Timestep Rejection (10ns -> 15ns -> 12ns)   */
  /* ------------------------------------------------------------------------ */
  struct co_info info_a;
  memset(&info_a, 0, sizeof(info_a));
  info_a.out_fn = harness_out_fn;
  info_a.lib_argc = 1U;
  info_a.lib_argv = lib_args;

  harness_out_capture_t cap_a;
  memset(&cap_a, 0, sizeof(cap_a));
  g_active_cap = &cap_a;

  Cosim_setup(&info_a);
  if (!info_a.handle || info_a.in_count != 8U || info_a.out_count == 0U) {
    fprintf(stderr, "FAIL: Cosim_setup invalid counts (in=%u, out=%u)\n",
            info_a.in_count, info_a.out_count);
    return 1;
  }

  qz_dcosim_ctx_t* dc_a = qz_dcosim_get_ctx(&info_a);
  size_t st_bytes = qz_dcosim_snapshot_current(dc_a, NULL, 0U);
  uint8_t* snap_10ns = (uint8_t*)calloc(1, st_bytes);
  uint8_t* snap_15ns_spec = (uint8_t*)calloc(1, st_bytes);
  uint8_t* snap_a_final = (uint8_t*)calloc(1, st_bytes);

  /* 0ns..10ns: release async reset, clock threshold crossings */
  step_at(&info_a,  0.0, 0, 1, 0, 0, 0x5); /* async reset asserted */
  step_at(&info_a,  2.0, 0, 1, 1, 0, 0x5); /* release rst_n */
  step_at(&info_a,  5.0, 1, 1, 1, 1, 0x9); /* posedge clk + comp crossing */
  step_at(&info_a,  8.0, 0, 0, 1, 1, 0x9); /* negedge samp_clk_n! */
  step_at(&info_a, 10.0, 1, 1, 1, 0, 0xC); /* posedge clk @ 10ns */
  qz_dcosim_snapshot_current(dc_a, snap_10ns, st_bytes);

  /* SPECULATIVE 15ns step (will be rejected by SPICE LTE control!):
   * Inject bogus posedge/negedge, bogus async reset pulse, and bogus trim! */
  step_at(&info_a, 13.5, 0, 0, 1, 1, 0xF);
  step_at(&info_a, 15.0, 1, 0, 0, 1, 0x3);
  qz_dcosim_snapshot_current(dc_a, snap_15ns_spec, st_bytes);

  if (memcmp(snap_10ns, snap_15ns_spec, st_bytes) == 0) {
    fprintf(stderr, "FAIL: Speculative 15ns step did not mutate state!\n");
    return 1;
  }

  /* REJECTED TIMESTEP! SPICE rewinds from 15ns back to t = 12ns! */
  step_at(&info_a, 12.0, 0, 0, 1, 1, 0xA); /* true 12ns negedge + comp=1 */
  step_at(&info_a, 15.0, 1, 1, 1, 1, 0x6); /* true 15ns posedge */
  qz_dcosim_snapshot_current(dc_a, snap_a_final, st_bytes);

  uint64_t rb_cnt = qz_dcosim_rollback_count(dc_a);
  if (rb_cnt != 1U) {
    fprintf(stderr, "FAIL: Expected rollback_count == 1, got %llu\n",
            (unsigned long long)rb_cnt);
    return 1;
  }

  /* ------------------------------------------------------------------------ */
  /* Run B: Clean Monotonic Reference Trajectory (0 -> 2 -> 5 -> 8 -> 10 ->   */
  /*        12 -> 15ns, zero rejected steps)                                  */
  /* ------------------------------------------------------------------------ */
  struct co_info info_b;
  memset(&info_b, 0, sizeof(info_b));
  info_b.out_fn = harness_out_fn;
  info_b.lib_argc = 1U;
  info_b.lib_argv = lib_args;

  harness_out_capture_t cap_b;
  memset(&cap_b, 0, sizeof(cap_b));
  g_active_cap = &cap_b;

  Cosim_setup(&info_b);
  qz_dcosim_ctx_t* dc_b = qz_dcosim_get_ctx(&info_b);
  uint8_t* snap_b_final = (uint8_t*)calloc(1, st_bytes);

  step_at(&info_b,  0.0, 0, 1, 0, 0, 0x5);
  step_at(&info_b,  2.0, 0, 1, 1, 0, 0x5);
  step_at(&info_b,  5.0, 1, 1, 1, 1, 0x9);
  step_at(&info_b,  8.0, 0, 0, 1, 1, 0x9);
  step_at(&info_b, 10.0, 1, 1, 1, 0, 0xC);
  step_at(&info_b, 12.0, 0, 0, 1, 1, 0xA);
  step_at(&info_b, 15.0, 1, 1, 1, 1, 0x6);
  qz_dcosim_snapshot_current(dc_b, snap_b_final, st_bytes);

  /* Prove bit-exact state & output pin restoration! */
  if (memcmp(snap_a_final, snap_b_final, st_bytes) != 0) {
    fprintf(stderr,
            "FAIL: Rolled-back POD snapshot (%zu bytes) differs from clean reference!\n",
            st_bytes);
    return 1;
  }
  for (unsigned int b = 0; b < info_a.out_count && b < MAX_OUT_BITS; ++b) {
    if (cap_a.states[b] != cap_b.states[b]) {
      fprintf(stderr, "FAIL: Output bit %u state mismatch (%d vs %d)\n",
              b, (int)cap_a.states[b], (int)cap_b.states[b]);
      return 1;
    }
  }

  printf("PASS: XSPICE d_cosim rollback verified bit-exact (%zu state bytes, "
         "rollbacks=%llu, out_bits=%u)\n",
         st_bytes, (unsigned long long)rb_cnt, info_a.out_count);

  info_a.cleanup(&info_a);
  info_b.cleanup(&info_b);
  free(snap_10ns);
  free(snap_15ns_spec);
  free(snap_a_final);
  free(snap_b_final);
  return 0;
}
