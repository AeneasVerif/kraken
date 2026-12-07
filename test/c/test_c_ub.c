#ifndef TQBE_C_CATCH_UB
#error "test_c_ub.c must be compiled with -DTQBE_C_CATCH_UB=1"
#endif

#include "gen_bignum.h"
#include "gen_chacha.h"
#include "gen_edge.h"
#include "gen_ext.h"
#include "gen_lrat.h"
#include "tqbe_rt.h"

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Test runtime hooks: setjmp/longjmp UB+Exit capture & sparse byte memory
 * ========================================================================== */

static jmp_buf g_jmp;
static volatile int g_catch_active = 0;
static volatile int g_catch_kind = 0; /* 1 = UB, 2 = EXIT */
static char g_ub_msg[128];
static char g_exit_target[128];
static size_t g_exit_nargs = 0U;
static size_t g_exit_lens[8];
static uint8_t g_exit_bytes[8][64];

void tqbe_c_ub_handler(const char *msg) {
  if (!g_catch_active) {
    fprintf(stderr, "UNEXPECTED TQBE_C_UB: %s\n", msg ? msg : "");
    abort();
  }
  g_catch_kind = 1;
  snprintf(g_ub_msg, sizeof(g_ub_msg), "%s", msg ? msg : "");
  longjmp(g_jmp, 1);
}

void tqbe_c_exit_handler(const char *target, size_t nargs,
                         const uint8_t *const *args, const size_t *lens) {
  size_t i;
  if (!g_catch_active) {
    fprintf(stderr, "UNEXPECTED TQBE_C_EXIT: %s\n", target ? target : "");
    abort();
  }
  g_catch_kind = 2;
  snprintf(g_exit_target, sizeof(g_exit_target), "%s", target ? target : "");
  g_exit_nargs = nargs;
  for (i = 0U; i < nargs && i < 8U; ++i) {
    size_t len = lens[i];
    g_exit_lens[i] = len;
    if (len > 0U && len <= sizeof(g_exit_bytes[i]) && args[i] != NULL) {
      memcpy(g_exit_bytes[i], args[i], len);
    }
  }
  longjmp(g_jmp, 2);
}

#define MAX_SPARSE_BYTES 4096U
static uint64_t g_addrs[MAX_SPARSE_BYTES];
static uint8_t g_vals[MAX_SPARSE_BYTES];
static size_t g_nbytes = 0U;

static void mem_reset(void) { g_nbytes = 0U; }

static int mem_find(uint64_t addr) {
  size_t i;
  for (i = 0U; i < g_nbytes; ++i) {
    if (g_addrs[i] == addr) return (int)i;
  }
  return -1;
}

static void mem_map_byte(uint64_t addr, uint8_t v) {
  int idx = mem_find(addr);
  if (idx >= 0) {
    g_vals[idx] = v;
    return;
  }
  if (g_nbytes >= MAX_SPARSE_BYTES) {
    fprintf(stderr, "sparse memory overflow\n");
    abort();
  }
  g_addrs[g_nbytes] = addr;
  g_vals[g_nbytes] = v;
  ++g_nbytes;
}

static void mem_alloc(uint64_t base, size_t len, uint8_t init) {
  size_t i;
  for (i = 0U; i < len; ++i) mem_map_byte(base + (uint64_t)i, init);
}

static uint8_t mem_peek(uint64_t addr) {
  int idx = mem_find(addr);
  if (idx < 0) {
    fprintf(stderr, "mem_peek unmapped 0x%llx\n", (unsigned long long)addr);
    abort();
  }
  return g_vals[idx];
}

bool tqbe_c_mem_is_mapped(uint64_t addr) { return mem_find(addr) >= 0; }

uint8_t tqbe_c_mem_read(uint64_t addr) {
  int idx = mem_find(addr);
  if (idx < 0) TQBE_C_UB("load from unmapped byte");
  return g_vals[idx];
}

void tqbe_c_mem_write(uint64_t addr, uint8_t val) {
  int idx = mem_find(addr);
  if (idx < 0) TQBE_C_UB("store to unmapped byte");
  g_vals[idx] = val;
}

uint64_t ext_inc(uint64_t x) { return x + 100ULL; }

#define ASSERT_EQ(a, b)                                                       \
  do {                                                                        \
    uint64_t _va = (uint64_t)(a), _vb = (uint64_t)(b);                        \
    if (_va != _vb) {                                                         \
      fprintf(stderr, "ASSERT_EQ failed line %d: got 0x%llx exp 0x%llx\n",    \
              __LINE__, (unsigned long long)_va, (unsigned long long)_vb);    \
      abort();                                                                \
    }                                                                         \
  } while (0)

#define ASSERT_TRUE(c)                                                        \
  do {                                                                        \
    if (!(c)) {                                                               \
      fprintf(stderr, "ASSERT_TRUE failed line %d: %s\n", __LINE__, #c);      \
      abort();                                                                \
    }                                                                         \
  } while (0)

#define ASSERT_CATCH_UB(stmt)                                                 \
  do {                                                                        \
    g_catch_kind = 0;                                                         \
    g_catch_active = 1;                                                       \
    if (setjmp(g_jmp) == 0) {                                                 \
      stmt;                                                                   \
      g_catch_active = 0;                                                     \
      fprintf(stderr, "Expected UB at line %d: %s\n", __LINE__, #stmt);       \
      abort();                                                                \
    }                                                                         \
    g_catch_active = 0;                                                       \
    ASSERT_EQ(g_catch_kind, 1);                                               \
  } while (0)

#define ASSERT_CATCH_EXIT(stmt)                                               \
  do {                                                                        \
    g_catch_kind = 0;                                                         \
    g_catch_active = 1;                                                       \
    if (setjmp(g_jmp) == 0) {                                                 \
      stmt;                                                                   \
      g_catch_active = 0;                                                     \
      fprintf(stderr, "Expected EXIT at line %d: %s\n", __LINE__, #stmt);     \
      abort();                                                                \
    }                                                                         \
    g_catch_active = 0;                                                       \
    ASSERT_EQ(g_catch_kind, 2);                                               \
  } while (0)

static void pack_v4i32(const tqbe_pair_Pu32_u32Q_Pu32_u32Q_t *v,
                       uint64_t *lo, uint64_t *hi) {
  *lo = (uint64_t)v->first.first | ((uint64_t)v->first.second << 32);
  *hi = (uint64_t)v->second.first | ((uint64_t)v->second.second << 32);
}

static void mem_write_u32_le(uint64_t addr, uint32_t v) {
  size_t i;
  for (i = 0U; i < 4U; ++i) {
    mem_map_byte(addr + (uint64_t)i, (uint8_t)((v >> (8U * i)) & 0xFFU));
  }
}

static void mem_write_u64_le(uint64_t addr, uint64_t v) {
  size_t i;
  for (i = 0U; i < 8U; ++i) {
    mem_map_byte(addr + (uint64_t)i, (uint8_t)((v >> (8U * i)) & 0xFFULL));
  }
}

static uint64_t mem_read_u64_le(uint64_t addr) {
  uint64_t acc = 0ULL;
  size_t i;
  for (i = 0U; i < 8U; ++i) acc |= ((uint64_t)mem_peek(addr + (uint64_t)i) << (8U * i));
  return acc;
}

int main(void) {
  /* 1. bool_edge */
  {
    tqbe_ret_b_b_b_b_b_b_t r1 = bool_edge(true, false);
    ASSERT_EQ(r1._0, true);  ASSERT_EQ(r1._1, true);
    ASSERT_EQ(r1._2, false); ASSERT_EQ(r1._3, false);
    ASSERT_EQ(r1._4, true);  ASSERT_EQ(r1._5, true);
    tqbe_ret_b_b_b_b_b_b_t r2 = bool_edge(false, true);
    ASSERT_EQ(r2._0, false); ASSERT_EQ(r2._1, false);
    ASSERT_EQ(r2._2, true);  ASSERT_EQ(r2._3, true);
    ASSERT_EQ(r2._4, true);  ASSERT_EQ(r2._5, false);
  }

  /* 2. div_edge: sdiv0(INT64_MIN, -1), (x, 0), sdiv0(4-bit -8, -1), sdiv/srem/udiv UB */
  {
    uint64_t i64min = 0x8000000000000000ULL;
    uint64_t neg1 = 0xFFFFFFFFFFFFFFFFULL;
    tqbe_ret_u64_u64_u4_u64_t r = div_edge(i64min, neg1, 0U);
    ASSERT_EQ(r._0, i64min);
    ASSERT_EQ(r._1, 0ULL);
    ASSERT_EQ(r._2, 8U);
    ASSERT_EQ(r._3, neg1);
    tqbe_ret_u64_u64_u4_u64_t rz = div_edge(12345ULL, 0ULL, 0U);
    ASSERT_EQ(rz._0, 0ULL);
    ASSERT_EQ(rz._1, 0ULL);
    ASSERT_CATCH_UB((void)div_edge(i64min, neg1, 1U));
    ASSERT_CATCH_UB((void)div_edge(1ULL, 0ULL, 1U));
    ASSERT_CATCH_UB((void)div_edge(i64min, neg1, 2U));
    ASSERT_CATCH_UB((void)div_edge(1ULL, 0ULL, 3U));
  }

  /* 3. shift_edge: s = 0, 64, 65, negative ashr, rotl/rotr/fshl/fshr */
  {
    uint64_t x = 0x8000000000000003ULL;
    tqbe_ret_u64_u64_u64_u64_u64_u64_u64_t s0 = shift_edge(x, 0ULL);
    tqbe_ret_u64_u64_u64_u64_u64_u64_u64_t s64 = shift_edge(x, 64ULL);
    tqbe_ret_u64_u64_u64_u64_u64_u64_u64_t s1 = shift_edge(x, 1ULL);
    tqbe_ret_u64_u64_u64_u64_u64_u64_u64_t s65 = shift_edge(x, 65ULL);
    ASSERT_EQ(s0._0, x); ASSERT_EQ(s0._2, x); ASSERT_EQ(s0._5, x);
    ASSERT_EQ(s64._0, x); ASSERT_EQ(s64._2, x); ASSERT_EQ(s64._6, x);
    ASSERT_EQ(s1._0, 0x0000000000000006ULL);
    ASSERT_EQ(s1._1, 0x4000000000000001ULL);
    ASSERT_EQ(s1._2, 0xC000000000000001ULL);
    ASSERT_EQ(s1._3, 0x0000000000000007ULL);
    ASSERT_EQ(s1._4, 0xC000000000000001ULL);
    ASSERT_EQ(s1._5, 0x0000000000000006ULL);
    ASSERT_EQ(s1._6, 0x4000000000000001ULL);
    ASSERT_EQ(s65._0, s1._0); ASSERT_EQ(s65._2, s1._2); ASSERT_EQ(s65._5, s1._5);
  }

  /* 4. pair_edge: packed 9-bit & 2-bit layout + lane-wise pair ops */
  {
    tqbe_ret_Pb_u8Q_Pb_bQ_Pu8_u8Q_Pb_bQ_Pu16_u16Q_t r;
    mem_reset();
    mem_alloc(0x2000ULL, 2U, 0x5AU);
    mem_alloc(0x3000ULL, 1U, 0x5AU);
    r = pair_edge(0x2000ULL, 0x3000ULL);
    ASSERT_EQ(r._0.first, true);  ASSERT_EQ(r._0.second, 0xAAU);
    ASSERT_EQ(mem_peek(0x2000ULL), 0x55U);
    ASSERT_EQ(mem_peek(0x2001ULL), 0x01U);
    ASSERT_TRUE(!tqbe_c_mem_is_mapped(0x2002ULL));
    ASSERT_EQ(r._1.first, true);  ASSERT_EQ(r._1.second, false);
    ASSERT_EQ(mem_peek(0x3000ULL), 0x01U);
    ASSERT_TRUE(!tqbe_c_mem_is_mapped(0x3001ULL));
    ASSERT_EQ(r._2.first, 0U);    ASSERT_EQ(r._2.second, 0U);
    ASSERT_EQ(r._3.first, true);  ASSERT_EQ(r._3.second, true);
    ASSERT_EQ(r._4.first, 0x3412U); ASSERT_EQ(r._4.second, 0x7856U);
  }

  /* 5. jnz_hlt & mem_ub_edge */
  {
    ASSERT_EQ(jnz_hlt(true, 10ULL), 52ULL);
    ASSERT_CATCH_UB((void)jnz_hlt(false, 10ULL));
    mem_reset();
    mem_map_byte(0x4000ULL, 0U);
    mem_map_byte(0x4001ULL, 1U);
    mem_map_byte(0x4002ULL, 2U);
    mem_alloc(0x4100ULL, 7U, 0x77U);
    ASSERT_EQ(mem_ub_edge(true, 0x4000ULL), false);
    ASSERT_EQ(mem_ub_edge(true, 0x4001ULL), true);
    ASSERT_CATCH_UB((void)mem_ub_edge(true, 0x4002ULL));
    ASSERT_CATCH_UB((void)mem_ub_edge(true, 0x4003ULL));
    ASSERT_CATCH_UB((void)mem_ub_edge(false, 0x4100ULL));
    ASSERT_EQ(mem_peek(0x4100ULL), 0x77U);
  }

  /* 6. wide_bit_ops, fib_swap, call_keywords */
  {
    tqbe_ret_u64_b_u64_b_u64_u64_u64_u64_u64_u64_u64_u64_t r =
        wide_bit_ops(~0ULL, 1ULL, false);
    ASSERT_EQ(r._0, 0ULL);   ASSERT_EQ(r._1, true);
    ASSERT_EQ(r._2, ~0ULL - 1ULL); ASSERT_EQ(r._3, false);
    ASSERT_EQ(r._4, ~0ULL);  ASSERT_EQ(r._5, 0ULL);
    ASSERT_EQ(r._6, ~0ULL);  ASSERT_EQ(r._7, ~0ULL);
    ASSERT_EQ(r._8, 0ULL);   ASSERT_EQ(r._9, 0ULL);
    ASSERT_EQ(r._10, 63ULL); ASSERT_EQ(r._11, 64ULL);
    tqbe_ret_u64_b_u64_b_u64_u64_u64_u64_u64_u64_u64_u64_t rz =
        wide_bit_ops(0ULL, 0ULL, true);
    ASSERT_EQ(rz._8, 64ULL); ASSERT_EQ(rz._9, 64ULL);
    ASSERT_EQ(rz._10, 63ULL); ASSERT_EQ(rz._11, 0ULL);

    ASSERT_EQ(fib_swap(0ULL), 0ULL);
    ASSERT_EQ(fib_swap(10ULL), 55ULL);
    ASSERT_EQ(fib_swap(20ULL), 6765ULL);

    mem_reset();
    mem_alloc(0x5000ULL, 8U, 0U);
    tqbe_ret_b_u64_t ck = call_keywords(10ULL, 0x5000ULL);
    ASSERT_EQ(ck._0, true);
    ASSERT_EQ(ck._1, 10ULL + 7ULL + 100ULL + 200ULL + 301ULL);
    ASSERT_EQ(mem_read_u64_le(0x5000ULL), 0xCAFEULL);
  }

  /* 7. float_std & simd_sha */
  {
    float s_two = tqbe_u32_to_f32(0x40000000U);
    double d_three = tqbe_u64_to_f64(0x4008000000000000ULL);
    double d_neg5 = tqbe_u64_to_f64(0xC014000000000000ULL);
    double d_nine = tqbe_u64_to_f64(0x4022000000000000ULL);
    double d_nan = tqbe_u64_to_f64(0x7FF8000000000000ULL);
    tqbe_ret_fd_fd_b_b_u64_u64_t fr = float_std(s_two, d_three, d_neg5, d_nine);
    ASSERT_EQ(tqbe_f64_to_u64(fr._0), 0x3FF0000000000000ULL);
    ASSERT_EQ(tqbe_f64_to_u64(fr._1), 0x4008000000000000ULL);
    ASSERT_EQ(fr._2, true);
    ASSERT_EQ(fr._3, false);
    ASSERT_EQ(fr._4, 3ULL);
    ASSERT_EQ(fr._5, (uint64_t)(int64_t)(-5));
    ASSERT_CATCH_UB((void)float_std(s_two, d_nan, d_neg5, d_nine));
    ASSERT_CATCH_UB((void)float_std(s_two, d_neg5, d_neg5, d_nine));

    tqbe_pair_Pu32_u32Q_Pu32_u32Q_t va = {{0x11223344U, 0x55667788U}, {0x99AABBCCU, 0xDDEEFF00U}};
    tqbe_pair_Pu32_u32Q_Pu32_u32Q_t vb = {{0x00010203U, 0x04050607U}, {0x80090A0BU, 0x0C0D0E0FU}};
    tqbe_pair_Pu32_u32Q_Pu32_u32Q_t vc = {{0x428A2F98U, 0x71374491U}, {0xB5C0FBCFU, 0xE9B5DBA5U}};
    tqbe_ret_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_PPu32_u32Q_Pu32_u32QQ_t sr =
        simd_sha(va, vb, vc);
    uint64_t lo, hi;
    pack_v4i32(&sr._0, &lo, &hi); ASSERT_EQ(lo, 0x99aabbccddeeff00ULL); ASSERT_EQ(hi, 0x1122334455667788ULL);
    pack_v4i32(&sr._1, &lo, &hi); ASSERT_EQ(lo, 0x8877665544332211ULL); ASSERT_EQ(hi, 0x00ffeedd00bbaa99ULL);
    pack_v4i32(&sr._2, &lo, &hi); ASSERT_EQ(lo, 0x80090a0b04050607ULL); ASSERT_EQ(hi, 0x112233440c0d0e0fULL);
    pack_v4i32(&sr._3, &lo, &hi); ASSERT_EQ(lo, 0x0405778800013344ULL); ASSERT_EQ(hi, 0x0c0dff008009bbccULL);
    pack_v4i32(&sr._4, &lo, &hi); ASSERT_EQ(lo, 0xb755690e1d2e296dULL); ASSERT_EQ(hi, 0xd555c24396d39b87ULL);
    pack_v4i32(&sr._5, &lo, &hi); ASSERT_EQ(lo, 0x7a5b9bec99064a8bULL); ASSERT_EQ(hi, 0x246fe1443f70f131ULL);
    pack_v4i32(&sr._6, &lo, &hi); ASSERT_EQ(lo, 0x7c2bdc4cb586e58bULL); ASSERT_EQ(hi, 0x739fba6748048996ULL);
  }

  /* 8. extPreFns: bits0_128, float_hq, exit_edge, float_pair_ternlog, quad_huge_fptoui, exit_escapes */
  {
    tqbe_bits_0_t b0 = {0U};
    tqbe_bits_128_t i128min = {{0ULL, 0x8000000000000000ULL}};
    tqbe_bits_128_t neg1 = {{~0ULL, ~0ULL}};
    tqbe_ret_u0_u128_u128_u128_u128_u128_t r0 = bits0_128(b0, i128min, neg1, false);
    ASSERT_EQ(r0._1.data[0], 0ULL); ASSERT_EQ(r0._2.data[0], 0ULL);
    ASSERT_EQ(r0._3.data[0], 0ULL); ASSERT_EQ(r0._3.data[1], 0x8000000000000000ULL);
    ASSERT_EQ(r0._5.data[0], 0ULL); ASSERT_EQ(r0._5.data[1], 0ULL);
    tqbe_bits_128_t p100 = {{0ULL, 1ULL << 36}};
    tqbe_bits_128_t p30 = {{1ULL << 30, 0ULL}};
    tqbe_ret_u0_u128_u128_u128_u128_u128_t r1 = bits0_128(b0, p100, p30, false);
    ASSERT_EQ(r1._5.data[0], 0ULL); ASSERT_EQ(r1._5.data[1], 1ULL << 6);
    ASSERT_CATCH_UB((void)bits0_128(b0, p100, p30, true));

    tqbe_f16_t h1 = tqbe_u16_to_f16(0x3C00U), h3 = tqbe_u16_to_f16(0x4200U);
    tqbe_f128_t q4 = {{0ULL, 0x4001000000000000ULL}};
    tqbe_f128_t qp100 = {{0ULL, 0x4063000000000000ULL}};
    tqbe_ret_fh_fq_fq_u128_t fhqr = float_hq(h1, h3, q4, q4, qp100);
    ASSERT_EQ(fhqr._0.raw, 0x4400U);
    ASSERT_EQ(fhqr._2.data[0], 0ULL);
    ASSERT_EQ(fhqr._2.data[1], 0x4000000000000000ULL);
    ASSERT_EQ(fhqr._3.data[0], 0ULL);
    ASSERT_EQ(fhqr._3.data[1], 1ULL << 36);

    tqbe_f128_t qv = {{0x1122334455667788ULL, 0x99AABBCCDDEEFF00ULL}};
    ASSERT_CATCH_EXIT(exit_edge(true, q4));
    ASSERT_EQ(strcmp(g_exit_target, "abort_zero"), 0);
    ASSERT_EQ(g_exit_nargs, 0U);
    ASSERT_CATCH_EXIT(exit_edge(false, qv));
    ASSERT_EQ(strcmp(g_exit_target, "ext\"line\n1"), 0);
    ASSERT_EQ(g_exit_nargs, 4U);
    ASSERT_EQ(g_exit_lens[0], 16U);
    ASSERT_EQ(g_exit_lens[1], 1U); ASSERT_EQ(g_exit_bytes[1][0], 1U);
    ASSERT_EQ(g_exit_lens[2], 0U);
    ASSERT_EQ(g_exit_lens[3], 2U);
    ASSERT_EQ(g_exit_bytes[3][0], 0x57U); ASSERT_EQ(g_exit_bytes[3][1], 0x01U);

    ASSERT_CATCH_EXIT(exit_escapes());
    ASSERT_EQ(strcmp(g_exit_target, "ext\x01" "abc\x01" "7caf\xC3\xA9\xE2\x82\xAC"), 0);

    {
      tqbe_pair_fs_fd_t fp0 = {tqbe_u32_to_f32(0x7FC00000U), tqbe_u64_to_f64(0x4014000000000000ULL)};
      tqbe_pair_fs_fd_t fp1 = {tqbe_u32_to_f32(0x40000000U), tqbe_u64_to_f64(0x3FF0000000000000ULL)};
      tqbe_ret_Pfs_fdQ_Pb_bQ_Pfs_fdQ_u64_t pr =
          float_pair_ternlog(fp0, fp1, 0xF0F0ULL, 0xCCCCULL, 0xAAAAULL);
      ASSERT_EQ(pr._1.first, false);
      ASSERT_EQ(pr._1.second, true);
      ASSERT_EQ(tqbe_f32_to_u32(pr._2.first), 0x40000000U);
      ASSERT_EQ(tqbe_f64_to_u64(pr._2.second), 0x4014000000000000ULL);
      ASSERT_EQ(tqbe_f64_to_u64(pr._0.second), 0x4018000000000000ULL);
      ASSERT_EQ(pr._3, 0xE8E8ULL);
    }

    {
      tqbe_f128_t q_1e100 = {{0ULL, 0x4149000000000000ULL}};
      tqbe_f128_t q_neg05 = {{0ULL, 0xBFFE000000000000ULL}};
      tqbe_f128_t q_neg1 = {{0ULL, 0xBFFF000000000000ULL}};
      ASSERT_CATCH_UB((void)quad_huge_fptoui(q_1e100));
      ASSERT_EQ(quad_huge_fptoui(q_neg05), 0ULL);
      ASSERT_CATCH_UB((void)quad_huge_fptoui(q_neg1));
    }
  }

  /* 9. ChaCha20 RFC 8439 block check, Bignum 4x4 mul check, LRAT bytes, extern module */
  {
    static const uint32_t c_const[4] = {
        0x61707865U, 0x3320646eU, 0x79622d32U, 0x6b206574U};
    static const uint32_t exp_chacha[4] = {
        0xe4e7f110U, 0x15593bd1U, 0x1fdd0f50U, 0xc47120a3U};
    static const uint8_t dimacs[] = "p cnf 1 2\n1 0\n-1 0\n";
    /* Exact binary LRAT proof matching test/lrat_bytes_main.c */
    static const uint8_t lrat[] = {
        'a', 6, 2, 0, 2, 0, 'd', 2, 0, 'a', 8, 0, 6, 4, 0};
    uint32_t nonce[3] = {0x09000000U, 0x4a000000U, 0x00000000U};
    size_t i;
    mem_reset();
    mem_alloc(0x6000ULL, 64U, 0U);
    mem_alloc(0x6100ULL, 64U, 0U);
    for (i = 0U; i < 4U; ++i) mem_write_u32_le(0x6000ULL + i * 4U, c_const[i]);
    for (i = 0U; i < 8U; ++i) {
      uint32_t w = (uint32_t)(0x03020100U + 0x04040404U * (uint32_t)i);
      mem_write_u32_le(0x6010ULL + i * 4U, w);
    }
    mem_write_u32_le(0x6030ULL, 1U);
    for (i = 0U; i < 3U; ++i) mem_write_u32_le(0x6034ULL + i * 4U, nonce[i]);
    chacha20Block(0x6100ULL, 0x6000ULL);
    for (i = 0U; i < 4U; ++i) {
      uint32_t got = (uint32_t)mem_read_u64_le(0x6100ULL + i * 4U) & 0xFFFFFFFFU;
      ASSERT_EQ(got, exp_chacha[i]);
    }

    mem_reset();
    mem_alloc(0x7000ULL, 32U, 0U);
    mem_alloc(0x7100ULL, 32U, 0U);
    mem_alloc(0x7200ULL, 64U, 0U);
    mem_write_u64_le(0x7000ULL, 0x1000000000000000ULL);
    mem_write_u64_le(0x7100ULL, 16ULL);
    mul4x4(0x7200ULL, 0x7000ULL, 0x7100ULL);
    ASSERT_EQ(mem_read_u64_le(0x7200ULL), 0ULL);
    ASSERT_EQ(mem_read_u64_le(0x7208ULL), 1ULL);

    mem_reset();
    mem_alloc(0x8000ULL, sizeof(dimacs) - 1U, 0U);
    mem_alloc(0x8200ULL, sizeof(lrat), 0U);
    mem_alloc(0x8400ULL, 512U, 0U);
    for (i = 0U; i < sizeof(dimacs) - 1U; ++i) mem_map_byte(0x8000ULL + i, dimacs[i]);
    for (i = 0U; i < sizeof(lrat); ++i) mem_map_byte(0x8200ULL + i, lrat[i]);
    ASSERT_EQ(lrat_check_bytes(0x8000ULL, sizeof(dimacs) - 1U,
                               0x8200ULL, sizeof(lrat),
                               0x8400ULL, 512ULL), 1ULL);

    ASSERT_EQ(call_ext_inc(41ULL), 141ULL);
  }

  printf("ALL C99 CATCH_UB + CHACHA + BIGNUM + LRAT + EXTERN TESTS PASSED\n");
  return 0;
}
