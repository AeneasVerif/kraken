/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Synchronous XSPICE `d_cosim` Timestep Rejection & Rollback Test Harness
 * (`test_xspice_rollback.c`)
 *
 * Drives `qz_xspice_dcosim.c` through analog-to-digital threshold crossings,
 * posedge/negedge clock transitions, and verifies:
 *   1. Mid-step rollback (`10ns -> 15ns -> rollback to 12ns -> 15ns`).
 *   2. Exact-timestamp rollback (`0 -> 2 -> 5 -> 10 -> 5ns` with corrected inputs).
 *   3. Same-timestamp `method = Both` multi-iteration (zero double-stepping).
 *   4. 4-State (`Bits4X`) clock & data transitions (`1->X->1` spurious posedge
 *      suppressed, `1->X->0` negedge preserved, `X->1` data bit preserved).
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

static void drive_bit_state(struct co_info* info, unsigned int bit_idx,
                            Digital_State_t st) {
  Digital_t dv;
  dv.state = st;
  dv.strength = STRONG;
  info->in_fn(info, bit_idx, &dv);
}

static void drive_bit(struct co_info* info, unsigned int bit_idx, int val) {
  drive_bit_state(info, bit_idx, val ? ONE : ZERO);
}

static int read_out_u8(const harness_out_capture_t* cap, unsigned int bit0) {
  int val = 0;
  for (unsigned int k = 0; k < 8U; ++k) {
    Digital_State_t st = cap->states[bit0 + k];
    if (st == UNKNOWN) return -1;
    val = (val << 1) | ((st == ONE) ? 1 : 0);
  }
  return val;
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
    fprintf(stderr, "Usage: %s <path/to/libxspice_mixed_dut.so> [libxspice_mixed_dut_x4.so]\n",
            argv[0]);
    return 2;
  }
  const char* dut_so = argv[1];
  const char* dut_x4_so = (argc >= 3) ? argv[2] : NULL;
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

  /* ------------------------------------------------------------------------ */
  /* Test 2: Exact-Timestamp Rollback (`0 -> 2 -> 5 -> 10 -> 5ns -> 8ns`)     */
  /* Replaying `5ns` with corrected `comp`/`trim` MUST restore pre-`5ns` state*/
  /* ------------------------------------------------------------------------ */
  {
    struct co_info info_c, info_cr;
    memset(&info_c, 0, sizeof(info_c));
    memset(&info_cr, 0, sizeof(info_cr));
    info_c.out_fn = harness_out_fn;
    info_c.lib_argc = 1U;
    info_c.lib_argv = lib_args;
    info_cr.out_fn = harness_out_fn;
    info_cr.lib_argc = 1U;
    info_cr.lib_argv = lib_args;

    harness_out_capture_t cap_c, cap_cr;
    memset(&cap_c, 0, sizeof(cap_c));
    memset(&cap_cr, 0, sizeof(cap_cr));

    g_active_cap = &cap_c;
    Cosim_setup(&info_c);
    if (!info_c.handle) {
      fprintf(stderr, "FAIL: Test 2 Cosim_setup failed\n");
      return 1;
    }
    qz_dcosim_ctx_t* dc_c = qz_dcosim_get_ctx(&info_c);
    uint8_t* snap_c = (uint8_t*)calloc(1, st_bytes);
    uint8_t* snap_cr = (uint8_t*)calloc(1, st_bytes);

    step_at(&info_c,  0.0, 0, 1, 0, 0, 0x5);
    step_at(&info_c,  2.0, 0, 1, 1, 0, 0x5);
    step_at(&info_c,  5.0, 1, 1, 1, 1, 0x9); /* speculative 5ns (discarded!) */
    step_at(&info_c, 10.0, 0, 0, 1, 0, 0xC); /* speculative 10ns (discarded!) */
    /* Exact-timestamp rollback to 5ns with different comp/trim! */
    step_at(&info_c,  5.0, 1, 1, 1, 0, 0x3);
    step_at(&info_c,  8.0, 0, 0, 1, 1, 0x4);
    qz_dcosim_snapshot_current(dc_c, snap_c, st_bytes);

    if (qz_dcosim_rollback_count(dc_c) != 1U) {
      fprintf(stderr, "FAIL: Test 2 expected rollback_count == 1, got %llu\n",
              (unsigned long long)qz_dcosim_rollback_count(dc_c));
      return 1;
    }

    g_active_cap = &cap_cr;
    Cosim_setup(&info_cr);
    qz_dcosim_ctx_t* dc_cr = qz_dcosim_get_ctx(&info_cr);
    step_at(&info_cr, 0.0, 0, 1, 0, 0, 0x5);
    step_at(&info_cr, 2.0, 0, 1, 1, 0, 0x5);
    step_at(&info_cr, 5.0, 1, 1, 1, 0, 0x3);
    step_at(&info_cr, 8.0, 0, 0, 1, 1, 0x4);
    qz_dcosim_snapshot_current(dc_cr, snap_cr, st_bytes);

    if (memcmp(snap_c, snap_cr, st_bytes) != 0) {
      fprintf(stderr,
              "FAIL: Test 2 exact-timestamp rollback (`5ns`) POD snapshot mismatch!\n");
      return 1;
    }
    for (unsigned int b = 0; b < info_c.out_count && b < MAX_OUT_BITS; ++b) {
      if (cap_c.states[b] != cap_cr.states[b]) {
        fprintf(stderr, "FAIL: Test 2 output bit %u mismatch (%d vs %d)\n",
                b, (int)cap_c.states[b], (int)cap_cr.states[b]);
        return 1;
      }
    }
    info_c.cleanup(&info_c);
    info_cr.cleanup(&info_cr);
    free(snap_c);
    free(snap_cr);
  }

  /* ------------------------------------------------------------------------ */
  /* Test 3: Same-Timestamp `method = Both` Multi-Iteration (Zero Double-Step)*/
  /* ------------------------------------------------------------------------ */
  {
    struct co_info info_d, info_dr;
    memset(&info_d, 0, sizeof(info_d));
    memset(&info_dr, 0, sizeof(info_dr));
    info_d.out_fn = harness_out_fn;
    info_d.lib_argc = 1U;
    info_d.lib_argv = lib_args;
    info_dr.out_fn = harness_out_fn;
    info_dr.lib_argc = 1U;
    info_dr.lib_argv = lib_args;

    harness_out_capture_t cap_d, cap_dr;
    memset(&cap_d, 0, sizeof(cap_d));
    memset(&cap_dr, 0, sizeof(cap_dr));

    g_active_cap = &cap_d;
    Cosim_setup(&info_d);
    if (!info_d.handle || info_d.method != Both) {
      fprintf(stderr, "FAIL: Test 3 expected method == Both\n");
      return 1;
    }
    qz_dcosim_ctx_t* dc_d = qz_dcosim_get_ctx(&info_d);
    uint8_t* snap_d = (uint8_t*)calloc(1, st_bytes);
    uint8_t* snap_dr = (uint8_t*)calloc(1, st_bytes);

    step_at(&info_d, 0.0, 0, 1, 0, 0, 0x2);
    step_at(&info_d, 2.0, 0, 1, 1, 0, 0x2);
    /* NR iteration 1 at t = 5ns: posedge clk with comp=0, trim=0x2 */
    step_at(&info_d, 5.0, 1, 1, 1, 0, 0x2);
    /* Duplicate analog pass at t = 5ns with NO new input events -> must be no-op */
    info_d.vtime = 5.0e-9;
    info_d.step(&info_d);
    /* NR iteration 2 at SAME t = 5ns: only comp & trim update (clk stays 1!) */
    info_d.vtime = 5.0e-9;
    drive_bit(&info_d, 3U, 1); /* comp = 1 */
    drive_bit(&info_d, 4U, 0); /* trim = 0x7 = 0111 */
    drive_bit(&info_d, 5U, 1);
    drive_bit(&info_d, 6U, 1);
    drive_bit(&info_d, 7U, 1);
    info_d.step(&info_d);
    /* Final duplicate pass at t = 5ns */
    info_d.vtime = 5.0e-9;
    info_d.step(&info_d);
    qz_dcosim_snapshot_current(dc_d, snap_d, st_bytes);

    g_active_cap = &cap_dr;
    Cosim_setup(&info_dr);
    qz_dcosim_ctx_t* dc_dr = qz_dcosim_get_ctx(&info_dr);
    step_at(&info_dr, 0.0, 0, 1, 0, 0, 0x2);
    step_at(&info_dr, 2.0, 0, 1, 1, 0, 0x2);
    step_at(&info_dr, 5.0, 1, 1, 1, 1, 0x7);
    qz_dcosim_snapshot_current(dc_dr, snap_dr, st_bytes);

    if (memcmp(snap_d, snap_dr, st_bytes) != 0) {
      fprintf(stderr,
              "FAIL: Test 3 same-timestamp method=Both multi-iteration double-stepped!\n");
      return 1;
    }
    for (unsigned int b = 0; b < info_d.out_count && b < MAX_OUT_BITS; ++b) {
      if (cap_d.states[b] != cap_dr.states[b]) {
        fprintf(stderr, "FAIL: Test 3 output bit %u mismatch (%d vs %d)\n",
                b, (int)cap_d.states[b], (int)cap_dr.states[b]);
        return 1;
      }
    }
    info_d.cleanup(&info_d);
    info_dr.cleanup(&info_dr);
    free(snap_d);
    free(snap_dr);
  }

  /* ------------------------------------------------------------------------ */
  /* Test 4: 4-State (`Bits4X`) `1->X->1` Spurious Posedge Suppressed &       */
  /*         `1->X->0` Negedge Preserved & `X->1` Data Preserved              */
  /* ------------------------------------------------------------------------ */
  if (dut_x4_so != NULL) {
    const char* x4_args[1] = {dut_x4_so};
    struct co_info info_x;
    memset(&info_x, 0, sizeof(info_x));
    info_x.out_fn = harness_out_fn;
    info_x.lib_argc = 1U;
    info_x.lib_argv = x4_args;

    harness_out_capture_t cap_x;
    memset(&cap_x, 0, sizeof(cap_x));
    g_active_cap = &cap_x;

    Cosim_setup(&info_x);
    if (!info_x.handle || info_x.in_count != 8U || info_x.out_count != 17U) {
      fprintf(stderr, "FAIL: Test 4 4-state Cosim_setup invalid counts (%u/%u)\n",
              info_x.in_count, info_x.out_count);
      return 1;
    }

    step_at(&info_x, 0.0, 0, 1, 0, 0, 0x5); /* async reset */
    step_at(&info_x, 2.0, 0, 1, 1, 0, 0x5); /* release rst_n */
    step_at(&info_x, 5.0, 1, 1, 1, 1, 0x4); /* true posedge: cnt=0x05, lfsr=0x4B */
    if (read_out_u8(&cap_x, 1U) != 0x05 || read_out_u8(&cap_x, 9U) != 0x3C) {
      fprintf(stderr, "FAIL: Test 4 post-posedge expected cnt=0x05 neg=0x3C, got 0x%x/0x%x\n",
              read_out_u8(&cap_x, 1U), read_out_u8(&cap_x, 9U));
      return 1;
    }

    /* 1 -> X -> 1 glitch on posedge `clk`: MUST NOT fire a spurious posedge! */
    info_x.vtime = 6.0e-9;
    drive_bit_state(&info_x, 0U, UNKNOWN);
    info_x.step(&info_x);
    info_x.vtime = 7.0e-9;
    drive_bit_state(&info_x, 0U, ONE);
    info_x.step(&info_x);
    if (read_out_u8(&cap_x, 1U) != 0x05) {
      fprintf(stderr,
              "FAIL: Test 4 1->X->1 glitch fired spurious posedge (cnt=0x%x != 0x05)!\n",
              read_out_u8(&cap_x, 1U));
      return 1;
    }

    /* 1 -> X -> 0 falling edge on `samp_clk_n`: MUST preserve negedge! */
    info_x.vtime = 8.0e-9;
    drive_bit_state(&info_x, 1U, UNKNOWN);
    info_x.step(&info_x);
    if (read_out_u8(&cap_x, 9U) != 0x3C) {
      fprintf(stderr, "FAIL: Test 4 1->X prematurely fired negedge (neg=0x%x)!\n",
              read_out_u8(&cap_x, 9U));
      return 1;
    }
    info_x.vtime = 9.0e-9;
    drive_bit_state(&info_x, 1U, ZERO);
    info_x.step(&info_x);
    if (read_out_u8(&cap_x, 9U) != 0x4E) {
      fprintf(stderr,
              "FAIL: Test 4 1->X->0 dropped negedge (neg=0x%x != expected 0x4E)!\n",
              read_out_u8(&cap_x, 9U));
      return 1;
    }

    /* X -> 1 transition on data pin `comp_thresh`: MUST NOT corrupt to 0! */
    info_x.vtime = 10.0e-9;
    drive_bit_state(&info_x, 0U, ZERO);
    drive_bit_state(&info_x, 1U, ONE);
    drive_bit_state(&info_x, 3U, UNKNOWN); /* comp = X */
    drive_bit(&info_x, 4U, 0); /* trim = 0x1 */
    drive_bit(&info_x, 5U, 0);
    drive_bit(&info_x, 6U, 0);
    drive_bit(&info_x, 7U, 1);
    info_x.step(&info_x);

    info_x.vtime = 11.0e-9;
    drive_bit_state(&info_x, 0U, ONE);
    drive_bit_state(&info_x, 3U, ONE); /* comp: X -> 1! */
    info_x.step(&info_x);
    if (read_out_u8(&cap_x, 1U) != 0x07 || cap_x.states[0] != ZERO) {
      fprintf(stderr,
              "FAIL: Test 4 X->1 data transition corrupted (cnt=0x%x != 0x07, dac=%d)!\n",
              read_out_u8(&cap_x, 1U), (int)cap_x.states[0]);
      return 1;
    }

    info_x.cleanup(&info_x);
    printf("PASS: XSPICE 4-state (`1->X->1` suppressed, `1->X->0` preserved, `X->1` data preserved) verified!\n");
  }

  return 0;
}
