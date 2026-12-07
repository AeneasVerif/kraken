/* Coverage-guided libFuzzer target: C0 -> PrintC (wrapping-safe C99) vs strict native C99
 * (compiled WITHOUT -fwrapv/-fno-strict-aliasing under UBSan/ASan/signed-overflow/shift). */
#include "c0.h"
#include "c0_layout_printc.h"
#include "c0_leanrc_printc.h"
#include "c0_v4_printc.h"
#include "c0_extra_printc.h"
#include "c0_xedild_printc.h"
#include "gen_lrat.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Strict native C99 oracle declarations */
uint32_t pack_watch_bin(uint32_t lit, bool bin);
void set_clause_bits(void *c, uint32_t glue, bool garbage, uint32_t used);
uint32_t read_clause_header_word(void *c);
uint64_t read_lean_header_word(void *o);
bool lean_is_scalar(void *o);
void *lean_box(uint64_t n);
uint64_t lean_unbox(void *o);
void lean_inc(void *o);
void lean_dec(void *o);
uint32_t analyze_goto_demo(uint32_t *buf, uint32_t n, uint32_t limit);
typedef struct { uint32_t _0; uint32_t _1; } nat_u32_pair_t;
nat_u32_pair_t divmod_u32(uint32_t a, uint32_t b);
uint32_t sum_divmod_u32(uint32_t a, uint32_t b);
int32_t find_guarded(int32_t *arr, uint64_t n, int32_t target);
uint64_t sum_pos64(int64_t *arr, uint64_t n);
uint32_t test_intrinsics(uint32_t x32, uint64_t x64, double d);
typedef struct { uint32_t _0; uint32_t _1; uint32_t _2; } nat_u32_t3_t;
nat_u32_t3_t test_switch_loops(uint32_t mode, uint32_t n);
uint32_t xed_ild_decode_len(const uint8_t *buf, uint64_t cap);

static uint64_t g_nat_freed_acc = 0ULL;
static uint64_t g_pc_freed_acc = 0ULL;

void c0_free_obj(void *o);
void c0_free_obj(void *o) {
  g_nat_freed_acc = (g_nat_freed_acc * 1315423911ULL) ^ (uint64_t)(uintptr_t)o;
}

void pc_c0_free_obj(uint64_t o) {
  g_pc_freed_acc = (g_pc_freed_acc * 1315423911ULL) ^ o;
}

#define FZ_ASSERT(cond)                                                       \
  do {                                                                        \
    if (!(cond)) {                                                            \
      fprintf(stderr, "FUZZ DIFF MISMATCH at %s:%d: %s\n",                    \
              __FILE__, __LINE__, #cond);                                     \
      abort();                                                                \
    }                                                                         \
  } while (0)

static uint32_t load_le32(const uint8_t *p) {
  uint32_t v = 0U;
  memcpy(&v, p, 4U);
  return v;
}

static uint64_t load_le64(const uint8_t *p) {
  uint64_t v = 0ULL;
  memcpy(&v, p, 8U);
  return v;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  /* 1. x86-64 XED ILD differential check on exact-sized ASan heap buffer */
  {
    uint8_t *exact = (uint8_t *)malloc(size == 0U ? 1U : size);
    if (!exact) abort();
    if (size > 0U) memcpy(exact, data, size);
    uint32_t nl = xed_ild_decode_len(exact, (uint64_t)size);
    uint32_t pl = pc_xed_ild_decode_len((uint64_t)(uintptr_t)exact, (uint64_t)size);
    FZ_ASSERT(nl == pl);
    FZ_ASSERT(nl <= 15U && nl <= size);
    free(exact);
  }

  /* 2. Scalar / struct / bitfield / multi-return / switch / loop differential checks */
  if (size >= 24U) {
    uint32_t a = load_le32(data);
    uint32_t b = load_le32(data + 4U);
    uint64_t x64 = load_le64(data + 8U);
    uint64_t fbits = load_le64(data + 16U);
    double d = 0.0;
    memcpy(&d, &fbits, 8U);

    FZ_ASSERT(pack_watch_bin(a, (b & 1U) != 0U) ==
              pc_pack_watch_bin(a, (b & 1U) != 0U));

    uint64_t cl_nat[2] = {x64, fbits};
    uint64_t cl_pc[2] = {x64, fbits};
    set_clause_bits(cl_nat, a, (b & 2U) != 0U, b >> 27);
    pc_set_clause_bits((uint64_t)(uintptr_t)cl_pc, a, (b & 2U) != 0U, b >> 27);
    FZ_ASSERT(memcmp(cl_nat, cl_pc, 16U) == 0);
    FZ_ASSERT(read_clause_header_word(cl_nat) ==
              pc_read_clause_header_word((uint64_t)(uintptr_t)cl_pc));
    FZ_ASSERT(read_lean_header_word(cl_nat) ==
              pc_read_lean_header_word((uint64_t)(uintptr_t)cl_pc));

    uint64_t unboxed = x64 & 0x7FFFFFFFFFFFFFFFULL;
    void *boxed_nat = lean_box(unboxed);
    uint64_t boxed_pc = pc_lean_box(unboxed);
    FZ_ASSERT((uint64_t)(uintptr_t)boxed_nat == boxed_pc);
    FZ_ASSERT(lean_is_scalar(boxed_nat) == pc_lean_is_scalar(boxed_pc));
    FZ_ASSERT(lean_unbox(boxed_nat) == pc_lean_unbox(boxed_pc));

    /* Refcount + cold worklist dec differential check on identical 2-node object graph */
    {
      uint64_t graph_nat[6] = {0}, graph_pc[6] = {0};
      /* child at [4]: rc=1, tag=245 (scalar leaf), parent at [0]: rc=1, nobjs=1, tag=0 */
      graph_nat[4] = 1ULL | (245ULL << 56);
      graph_nat[0] = ((uint64_t)((a & 3U) + 1U)) | (1ULL << 48);
      graph_nat[1] = (uint64_t)(uintptr_t)&graph_nat[4];

      graph_pc[4] = 1ULL | (245ULL << 56);
      graph_pc[0] = ((uint64_t)((a & 3U) + 1U)) | (1ULL << 48);
      graph_pc[1] = (uint64_t)(uintptr_t)&graph_pc[4];

      g_nat_freed_acc = 0ULL;
      g_pc_freed_acc = 0ULL;
      lean_inc(graph_nat);
      pc_lean_inc((uint64_t)(uintptr_t)graph_pc);
      lean_dec(graph_nat);
      pc_lean_dec((uint64_t)(uintptr_t)graph_pc);
      lean_dec(graph_nat);
      pc_lean_dec((uint64_t)(uintptr_t)graph_pc);
      FZ_ASSERT((g_nat_freed_acc != 0ULL) == (g_pc_freed_acc != 0ULL));
    }

    uint32_t nz_b = (b == 0U) ? 1U : b;
    nat_u32_pair_t dm_n = divmod_u32(a, nz_b);
    tqbe_ret_u32_u32_t dm_p = pc_divmod_u32(a, nz_b);
    FZ_ASSERT(dm_n._0 == dm_p._0 && dm_n._1 == dm_p._1);
    FZ_ASSERT(sum_divmod_u32(a, nz_b) == pc_sum_divmod_u32(a, nz_b));

    FZ_ASSERT(test_intrinsics(a, x64, d) == pc_test_intrinsics(a, x64, d));

    uint32_t n_iter = (b & 31U) + 1U;
    nat_u32_t3_t sw_n = test_switch_loops(a, n_iter);
    tqbe_ret_u32_u32_u32_t sw_p = pc_test_switch_loops(a, n_iter);
    FZ_ASSERT(sw_n._0 == sw_p._0 && sw_n._1 == sw_p._1 && sw_n._2 == sw_p._2);

    /* Array-backed analyze_goto_demo, find_guarded, and sum_pos64 */
    size_t rem = size - 24U;
    size_t n32 = rem / 4U;
    if (n32 > 32U) n32 = 32U;
    uint32_t *u32_arr = (uint32_t *)malloc(n32 == 0U ? 4U : (n32 * 4U));
    int32_t *i32_arr = (int32_t *)malloc(n32 == 0U ? 4U : (n32 * 4U));
    if (!u32_arr || !i32_arr) abort();
    if (n32 > 0U) {
      memcpy(u32_arr, data + 24U, n32 * 4U);
      memcpy(i32_arr, data + 24U, n32 * 4U);
    }
    FZ_ASSERT(analyze_goto_demo(u32_arr, (uint32_t)n32, b) ==
              pc_analyze_goto_demo((uint64_t)(uintptr_t)u32_arr, (uint32_t)n32, b));
    FZ_ASSERT((uint32_t)find_guarded(i32_arr, (uint64_t)n32, (int32_t)a) ==
              pc_find_guarded((uint64_t)(uintptr_t)i32_arr, (uint64_t)n32, a));
    free(u32_arr);
    free(i32_arr);

    size_t n64 = rem / 8U;
    if (n64 > 16U) n64 = 16U;
    int64_t *i64_arr = (int64_t *)malloc(n64 == 0U ? 8U : (n64 * 8U));
    if (!i64_arr) abort();
    if (n64 > 0U) memcpy(i64_arr, data + 24U, n64 * 8U);
    FZ_ASSERT(sum_pos64(i64_arr, (uint64_t)n64) ==
              pc_sum_pos64((uint64_t)(uintptr_t)i64_arr, (uint64_t)n64));
    free(i64_arr);
  }

  /* 3. PrintC LRAT byte checker fuzzing on ASan-isolated DIMACS + LRAT slices */
  if (size >= 2U) {
    size_t split = (size_t)data[0] % size;
    size_t d_len = split > 0U ? split - 1U : 0U;
    size_t l_len = size - 1U - d_len;
    uint8_t *dbuf = (uint8_t *)malloc(d_len == 0U ? 1U : d_len);
    uint8_t *lbuf = (uint8_t *)malloc(l_len == 0U ? 1U : l_len);
    uint8_t *wbuf = (uint8_t *)calloc(1024U, 1U);
    if (!dbuf || !lbuf || !wbuf) abort();
    if (d_len > 0U) memcpy(dbuf, data + 1U, d_len);
    if (l_len > 0U) memcpy(lbuf, data + 1U + d_len, l_len);
    uint64_t ok = lrat_check_bytes(
        (uint64_t)(uintptr_t)dbuf, (uint64_t)d_len,
        (uint64_t)(uintptr_t)lbuf, (uint64_t)l_len,
        (uint64_t)(uintptr_t)wbuf, 1024ULL);
    FZ_ASSERT(ok == 0ULL || ok == 1ULL);
    free(wbuf);
    free(lbuf);
    free(dbuf);
  }

  return 0;
}
